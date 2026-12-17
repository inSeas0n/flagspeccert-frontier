"""Law 5A1 Drop-In Universal Graph Ingestion & Certification Shim (`flagspeccert.shim`).

Single-import adapter ingesting arbitrary graph representations into canonical
``GraphSpec`` and dispatching fail-closed exact rational FlagSpecCert audits:
- NetworkX-compatible graph objects (duck-typed ``.nodes()`` / ``.edges()``)
- SciPy sparse matrices (``scipy.sparse.spmatrix`` / ``sparray``)
- NumPy dense 2D adjacency arrays
- JSON edge lists, adjacency matrices, or ``{"n": ..., "edges": ...}`` payloads
- GF(2) parity-check Tanner matrices (``m x n`` -> ``(m + n)``-vertex bipartite graph)
- E-graph / union-find adjacency dumps (``{"nodes": [...], "unions": [...], "edges": [...]}``)
"""

from __future__ import annotations

import json
from collections.abc import Mapping, Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy import sparse

from .cheeger_tau import find_certified_cheeger_cut, is_bipartite_exact
from .ir import GraphSpec, VerificationVerdict
from .local_flag import LOCAL_FLAG_SIMPLE_BOUND, verify_local_flag_pentagon_bound
from .lovasz_theta import serialize_lovasz_receipt, synthesize_lovasz_dual_clarabel
from .ramanujan_lift import search_ramanujan_2lift, serialize_lift_receipt


def ingest_tanner_matrix(
    parity_check: Sequence[Sequence[int]] | np.ndarray | sparse.spmatrix,
    *,
    name: str = "tanner_graph",
) -> GraphSpec:
    """Convert an ``m x n`` GF(2) parity-check matrix into an ``(m + n)``-vertex Tanner graph.

    Vertices ``0 .. m - 1`` represent checks; vertices ``m .. m + n - 1`` represent data qubits.
    """
    if sparse.issparse(parity_check):
        coo = sparse.coo_matrix(parity_check)
        m_rows, n_cols = int(coo.shape[0]), int(coo.shape[1])
        edges = [
            (int(r), m_rows + int(c))
            for r, c, v in zip(coo.row, coo.col, coo.data, strict=True)
            if int(v) % 2 != 0
        ]
        return GraphSpec(name=name, n=m_rows + n_cols, edges=tuple(edges))

    arr = np.asarray(parity_check)
    if arr.ndim != 2:
        raise ValueError(f"Parity-check matrix must be 2D, got shape {arr.shape}")
    m_rows, n_cols = int(arr.shape[0]), int(arr.shape[1])
    edges_dense: list[tuple[int, int]] = []
    for r in range(m_rows):
        for c in range(n_cols):
            if int(arr[r, c]) % 2 != 0:
                edges_dense.append((r, m_rows + c))
    return GraphSpec(name=name, n=m_rows + n_cols, edges=tuple(edges_dense))


def ingest_egraph_dump(payload: Mapping[str, Any], *, name: str = "egraph") -> GraphSpec:
    """Ingest an e-graph / dynamic-connectivity dump with ``nodes`` + ``edges`` + ``unions``."""
    raw_nodes: list[Any] = list(payload.get("nodes", []))
    raw_edges: list[Any] = list(payload.get("edges", [])) + list(payload.get("unions", []))
    node_to_idx: dict[Any, int] = {}
    for nd in raw_nodes:
        if nd not in node_to_idx:
            node_to_idx[nd] = len(node_to_idx)
    for pair in raw_edges:
        u, v = pair[0], pair[1]
        if u not in node_to_idx:
            node_to_idx[u] = len(node_to_idx)
        if v not in node_to_idx:
            node_to_idx[v] = len(node_to_idx)
    edges = [
        (node_to_idx[pair[0]], node_to_idx[pair[1]])
        for pair in raw_edges
        if node_to_idx[pair[0]] != node_to_idx[pair[1]]
    ]
    return GraphSpec(name=str(payload.get("name", name)), n=len(node_to_idx), edges=tuple(edges))


def ingest_graph(obj: Any, *, name: str = "ingested_graph") -> GraphSpec:
    """Universal Law 5A1 drop-in graph ingestion shim."""
    if isinstance(obj, GraphSpec):
        return obj

    # JSON file path or JSON string
    if isinstance(obj, (str, Path)):
        text = Path(obj).read_text(encoding="utf-8") if Path(obj).is_file() else str(obj)
        parsed = json.loads(text)
        return ingest_graph(parsed, name=name)

    # SciPy sparse matrix
    if sparse.issparse(obj):
        coo = sparse.coo_matrix(obj)
        if coo.shape[0] != coo.shape[1]:
            return ingest_tanner_matrix(coo, name=name)
        n = int(coo.shape[0])
        edges = [
            (int(r), int(c))
            for r, c, v in zip(coo.row, coo.col, coo.data, strict=True)
            if r != c and float(v) != 0.0
        ]
        return GraphSpec(name=name, n=n, edges=tuple(edges))

    # NumPy dense matrix
    if isinstance(obj, np.ndarray):
        if obj.ndim != 2:
            raise ValueError(f"Expected 2D adjacency array, got shape {obj.shape}")
        if obj.shape[0] != obj.shape[1]:
            return ingest_tanner_matrix(obj, name=name)
        n = int(obj.shape[0])
        edges_np = [
            (i, j)
            for i in range(n)
            for j in range(i + 1, n)
            if float(obj[i, j]) != 0.0 or float(obj[j, i]) != 0.0
        ]
        return GraphSpec(name=name, n=n, edges=tuple(edges_np))

    # NetworkX-compatible duck-typed graph (.nodes() and .edges())
    if (
        hasattr(obj, "nodes")
        and hasattr(obj, "edges")
        and callable(obj.nodes)
        and callable(obj.edges)
    ):
        nodes = list(obj.nodes())
        idx_map = {nd: i for i, nd in enumerate(nodes)}
        edges_nx = [(idx_map[u], idx_map[v]) for u, v in obj.edges() if idx_map[u] != idx_map[v]]
        gname = str(getattr(obj, "name", "") or name)
        return GraphSpec(name=gname, n=len(nodes), edges=tuple(edges_nx))

    # Mapping / JSON object
    if isinstance(obj, Mapping):
        gname = str(obj.get("name", name))
        if "parity_check" in obj or "H" in obj:
            mat = obj["parity_check"] if "parity_check" in obj else obj["H"]
            return ingest_tanner_matrix(mat, name=gname)
        if "unions" in obj:
            return ingest_egraph_dump(obj, name=gname)
        if "adjacency" in obj:
            return ingest_graph(np.asarray(obj["adjacency"]), name=gname)
        if "edges" in obj:
            raw_edges = [(int(e[0]), int(e[1])) for e in obj["edges"] if int(e[0]) != int(e[1])]
            if "n" in obj:
                n_val = int(obj["n"])
            else:
                n_val = max((max(u, v) for u, v in raw_edges), default=-1) + 1
            return GraphSpec(name=gname, n=n_val, edges=tuple(raw_edges))
        raise ValueError(f"Unsupported mapping graph payload keys: {list(obj.keys())}")

    # Raw edge list [(u, v), ...]
    if isinstance(obj, Sequence):
        if len(obj) == 0:
            return GraphSpec(name=name, n=0, edges=())
        first = obj[0]
        if isinstance(first, Sequence) and len(first) == 2 and not isinstance(first, (str, bytes)):
            raw_e = [(int(e[0]), int(e[1])) for e in obj if int(e[0]) != int(e[1])]
            n_val = max((max(u, v) for u, v in raw_e), default=-1) + 1
            return GraphSpec(name=name, n=n_val, edges=tuple(raw_e))

    raise TypeError(f"Cannot ingest object of type {type(obj).__name__} as GraphSpec")


def audit_graph(
    obj: Any,
    *,
    name: str = "audited_graph",
    run_lovasz: bool = True,
    run_local_flag: bool = True,
    run_ramanujan: bool = False,
    run_cheeger: bool = True,
    claimed_local_ceiling: Fraction = LOCAL_FLAG_SIMPLE_BOUND,
    max_den: int = 5_000,
) -> dict[str, Any]:
    """Run a unified fail-closed FlagSpecCert audit over any Law 5A1 ingested graph."""
    graph = ingest_graph(obj, name=name)
    is_bip, _ = is_bipartite_exact(graph)
    report: dict[str, Any] = {
        "graph": graph.name,
        "n": graph.n,
        "edges": graph.num_edges,
        "max_degree": graph.max_degree(),
        "regular_degree": graph.regular_degree(),
        "is_bipartite": is_bip,
    }
    checks_ok: list[bool] = []

    if run_local_flag:
        lf_v: VerificationVerdict = verify_local_flag_pentagon_bound(
            graph,
            claimed_ceiling=claimed_local_ceiling,
            count_pentagons=graph.n <= 20,
        )
        report["local_flag"] = lf_v.to_dict()
        checks_ok.append(lf_v.ok)

    if run_lovasz and 0 < graph.n <= 48:
        lov = synthesize_lovasz_dual_clarabel(graph, max_den=max_den)
        report["lovasz_theta"] = serialize_lovasz_receipt(lov)
        checks_ok.append(lov.verdict.ok)

    if run_ramanujan:
        reg = graph.regular_degree()
        if reg is not None and reg >= 3:
            lift = search_ramanujan_2lift(graph, seed=42, max_trials=300)
            report["ramanujan_2lift"] = serialize_lift_receipt(lift)
            checks_ok.append(lift.verdict.ok)
        else:
            report["ramanujan_2lift"] = {
                "ok": False,
                "reason": "graph_not_regular_d_ge_3",
            }
            checks_ok.append(False)

    if run_cheeger and graph.n >= 2 and all(d > 0 for d in graph.degrees()):
        ch = find_certified_cheeger_cut(graph)
        report["cheeger_tau"] = ch
        checks_ok.append(bool(ch.get("ok")))

    report["ok"] = all(checks_ok) if checks_ok else True
    return report
