"""Pillar 4 (FS4a / FS4b + BUG4a / BUG4b): Bilu-Linial Ramanujan 2-Lifts & Garland Links.

Zero-float exact rational / integer verification for arXiv:2610.39485 and arXiv:2603.06156:
- FS4a: Bilu-Linial H_2 block conjugation ``A(G_s) ~ A_G (+) A_s``, exact integer PSD
  defect ``4(d - 1) I_n - A_s^2 = L D L^T >= 0`` certifying ``|mu| <= 2 sqrt(d - 1)``,
  BFS spanning-forest switching-gauge canonicalizer ``D_g A_s D_g`` detecting trivial
  and gauge-equivalent signings (including the K4 2-disjoint-edge trap -> ``-A_{K4}``),
  and Hilbert-modular mod-2^n tower verification (``d = p + 1, p == 1 (mod 17)``).
- FS4b: Colorable 2D simplicial complex verification (proper 3-coloring, connected
  vertex links, exact Garland/Oppenheim trickle-down ``0 <= gamma < 1/2`` guard).
"""

from __future__ import annotations

import math
import random
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import numpy as np

from .ir import DEFAULT_MAX_DEN_BITS, GraphSpec, VerificationVerdict
from .rat_ldlt import (
    RatMatrix,
    RatVector,
    exact_ldlt_factor,
    mat_mul_exact,
    mat_vec_exact,
    quad_form_exact,
    verify_ldlt_exact,
)


@dataclass(frozen=True)
class LiftStepReceipt:
    """Receipt for a single Ramanujan 2-lift step."""

    level: int
    base_n: int
    lifted_n: int
    degree: int
    verdict: VerificationVerdict
    negative_edges: tuple[tuple[int, int], ...]
    canonical_gauge_key: tuple[tuple[int, int], ...]
    max_new_eig_float: float
    ramanujan_bound_float: float
    trials: int


def _normalize_edge_set(
    edges: set[tuple[int, int]] | list[tuple[int, int]],
) -> set[tuple[int, int]]:
    return {(min(u, v), max(u, v)) for u, v in edges}


def signed_adjacency_matrix(
    graph: GraphSpec,
    negative_edges: set[tuple[int, int]] | list[tuple[int, int]],
) -> RatMatrix:
    """Build exact ``{-1, 0, +1}`` signed adjacency matrix ``A_s``."""
    neg = _normalize_edge_set(negative_edges)
    mat: RatMatrix = [[Fraction(0)] * graph.n for _ in range(graph.n)]
    for u, v in graph.edges:
        val = Fraction(-1) if (u, v) in neg else Fraction(1)
        mat[u][v] = val
        mat[v][u] = val
    return mat


def build_2lift_graph(
    graph: GraphSpec,
    negative_edges: set[tuple[int, int]] | list[tuple[int, int]],
    *,
    name: str | None = None,
) -> GraphSpec:
    """Construct the explicit ``2n``-vertex Bilu-Linial 2-lift graph ``G_s``."""
    neg = _normalize_edge_set(negative_edges)
    n = graph.n
    lifted_edges: list[tuple[int, int]] = []
    for u, v in graph.edges:
        if (u, v) in neg:
            # Cross-sheet edges
            lifted_edges.append((u, n + v))
            lifted_edges.append((n + u, v))
        else:
            # Parallel-sheet edges
            lifted_edges.append((u, v))
            lifted_edges.append((n + u, n + v))
    return GraphSpec(name=name or f"{graph.name}_2lift", n=2 * n, edges=tuple(lifted_edges))


def verify_h2_block_diag_exact(
    graph: GraphSpec,
    negative_edges: set[tuple[int, int]] | list[tuple[int, int]],
) -> bool:
    """Verify exact ``(H_2 (x) I_n)^T A(G_s) (H_2 (x) I_n) = 2 (A_G (+) A_s)``."""
    n = graph.n
    lifted = build_2lift_graph(graph, negative_edges)
    lifted_adj = lifted.adj_matrix_bool()
    a_lifted: RatMatrix = [
        [Fraction(1 if lifted_adj[i][j] else 0) for j in range(2 * n)] for i in range(2 * n)
    ]
    base_adj = graph.adj_matrix_bool()
    a_g: RatMatrix = [[Fraction(1 if base_adj[i][j] else 0) for j in range(n)] for i in range(n)]
    a_s = signed_adjacency_matrix(graph, negative_edges)
    # Test on every standard basis vector e_k in both symmetric (e_k, e_k) and skew (e_k, -e_k)
    for k in range(n):
        v_sym = [Fraction(1 if (i == k or i == n + k) else 0) for i in range(2 * n)]
        v_skw = [
            Fraction(1) if i == k else (Fraction(-1) if i == n + k else Fraction(0))
            for i in range(2 * n)
        ]
        res_sym = mat_vec_exact(a_lifted, v_sym)
        res_skw = mat_vec_exact(a_lifted, v_skw)
        for i in range(n):
            if res_sym[i] != a_g[i][k] or res_sym[n + i] != a_g[i][k]:
                return False
            if res_skw[i] != a_s[i][k] or res_skw[n + i] != -a_s[i][k]:
                return False
    return True


def canonicalize_switching_gauge(
    graph: GraphSpec,
    negative_edges: set[tuple[int, int]] | list[tuple[int, int]],
) -> tuple[tuple[int, ...], tuple[tuple[int, int], ...]]:
    """Compute canonical switching gauge ``(g, canon_neg_edges)`` via BFS spanning forest.

    Sets every spanning-forest edge sign to ``+1`` using vertex switches ``g in {-1, +1}^n``.
    Two signings are switching-equivalent iff they yield the exact same ``canon_neg_edges``.
    In particular, ``canon_neg_edges == ()`` iff ``A_s`` is gauge-equivalent to ``+A_G``!
    """
    neg = _normalize_edge_set(negative_edges)
    adj = graph.adj_sets()
    gauge: list[int] = [0] * graph.n
    for root in range(graph.n):
        if gauge[root] != 0:
            continue
        gauge[root] = 1
        q: deque[int] = deque([root])
        while q:
            u = q.popleft()
            for v in sorted(adj[u]):
                if gauge[v] == 0:
                    edge = (min(u, v), max(u, v))
                    s_uv = -1 if edge in neg else 1
                    # Want gauge[u] * s_uv * gauge[v] = +1
                    gauge[v] = gauge[u] * s_uv
                    q.append(v)
    canon_neg: list[tuple[int, int]] = []
    for u, v in graph.edges:
        s_uv = -1 if (u, v) in neg else 1
        if gauge[u] * s_uv * gauge[v] == -1:
            canon_neg.append((u, v))
    return (tuple(gauge), tuple(sorted(canon_neg)))


def is_gauge_equivalent_to_neg_base(
    graph: GraphSpec,
    negative_edges: set[tuple[int, int]] | list[tuple[int, int]],
) -> bool:
    """Return True iff ``A_s`` is switching-equivalent to ``-A_G`` (e.g., K4 2-edge trap)."""
    all_edges = set(graph.edges)
    neg = _normalize_edge_set(negative_edges)
    flipped = all_edges.difference(neg)
    _, canon_flipped = canonicalize_switching_gauge(graph, flipped)
    return len(canon_flipped) == 0


def ramanujan_defect_matrix(
    graph: GraphSpec,
    negative_edges: set[tuple[int, int]] | list[tuple[int, int]],
    *,
    degree: int | None = None,
) -> RatMatrix:
    """Compute exact integer matrix ``4(d - 1) I_n - A_s^2``."""
    d = degree if degree is not None else graph.regular_degree()
    if d is None or d < 2:
        raise ValueError(f"Graph {graph.name} must be d-regular with d >= 2, got {d}")
    a_s = signed_adjacency_matrix(graph, negative_edges)
    a_sq = mat_mul_exact(a_s, a_s)
    c_val = Fraction(4 * (d - 1))
    n = graph.n
    return [[(c_val if i == j else Fraction(0)) - a_sq[i][j] for j in range(n)] for i in range(n)]


def verify_ramanujan_lift_exact(
    graph: GraphSpec,
    negative_edges: set[tuple[int, int]] | list[tuple[int, int]],
    *,
    degree: int | None = None,
    lower: RatMatrix | None = None,
    diag: RatVector | None = None,
    reject_trivial_gauge: bool = True,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> VerificationVerdict:
    """Zero-float exact-Q Bilu-Linial Ramanujan 2-lift verifier (FS4a / BUG4a)."""
    d = degree if degree is not None else graph.regular_degree()
    if d is None or d < 3:
        return VerificationVerdict(
            ok=False,
            pillar="BUG4a",
            reason="graph_not_regular_d_ge_3",
            details={"graph": graph.name, "degree": d},
        )
    neg = _normalize_edge_set(negative_edges)
    edge_set = set(graph.edges)
    for e in neg:
        if e not in edge_set:
            return VerificationVerdict(
                ok=False,
                pillar="BUG4a",
                reason="signed_nonedge_present",
                details={"invalid_edge": list(e)},
            )

    gauge, canon_neg = canonicalize_switching_gauge(graph, neg)
    is_trivial_plus = len(canon_neg) == 0
    is_trivial_minus = is_gauge_equivalent_to_neg_base(graph, neg)

    defect = ramanujan_defect_matrix(graph, neg, degree=d)

    if reject_trivial_gauge and is_trivial_plus:
        ones = [Fraction(1)] * graph.n
        q_ones = quad_form_exact(defect, ones)
        return VerificationVerdict(
            ok=False,
            pillar="BUG4a",
            reason="ramanujan_trivial_lift_disconnected",
            exact_value=q_ones,
            int_witness=d * d,
            details={
                "graph": graph.name,
                "degree": d,
                "quad_on_ones": str(q_ones),
                "gauge": list(gauge),
            },
        )

    if lower is not None and diag is not None:
        ldlt = verify_ldlt_exact(defect, lower, diag, max_den_bits=max_den_bits)
    else:
        ldlt = exact_ldlt_factor(defect, max_den_bits=max_den_bits)

    if not ldlt.ok:
        reason = "ramanujan_gauge_trivial_or_psd_fail" if is_trivial_minus else "ramanujan_psd_fail"
        return VerificationVerdict(
            ok=False,
            pillar="BUG4a",
            reason=reason,
            exact_value=ldlt.counterexample_quad,
            int_witness=int(ldlt.counterexample_quad.numerator)
            if ldlt.counterexample_quad is not None
            else 0,
            details={
                "graph": graph.name,
                "degree": d,
                "gauge_equivalent_to_neg_base": is_trivial_minus,
                "ldlt_reason": ldlt.reason,
                "failing_index": ldlt.failing_index,
                "counterexample_quad": str(ldlt.counterexample_quad)
                if ldlt.counterexample_quad is not None
                else None,
                "counterexample_vec": [str(x) for x in ldlt.counterexample_vec]
                if ldlt.counterexample_vec is not None
                else None,
            },
        )

    return VerificationVerdict(
        ok=True,
        pillar="FS4a",
        reason="ok",
        exact_value=Fraction(4 * (d - 1)),
        int_witness=4 * (d - 1),
        details={
            "graph": graph.name,
            "n": graph.n,
            "degree": d,
            "neg_edge_count": len(neg),
            "canonical_neg_count": len(canon_neg),
            "max_den_bits": ldlt.max_den_bits,
        },
    )


def search_ramanujan_2lift(
    graph: GraphSpec,
    *,
    seed: int = 42,
    max_trials: int = 400,
) -> LiftStepReceipt:
    """Discover and exact-Q certify a non-trivial Ramanujan 2-lift signing of ``graph``."""
    d = graph.regular_degree()
    if d is None or d < 3:
        raise ValueError(f"Graph {graph.name} must be d-regular with d >= 3")
    bound = 2.0 * math.sqrt(d - 1)
    rng = random.Random(seed)
    edges = list(graph.edges)
    seen_gauges: set[tuple[tuple[int, int], ...]] = set()

    # Deterministic structured candidates first: single-edge flip, then random signings
    candidates: list[set[tuple[int, int]]] = [{edges[0]}]
    for _ in range(max_trials):
        cand = {e for e in edges if rng.random() < 0.5}
        candidates.append(cand)

    trials = 0
    best_eig = float("inf")
    for cand in candidates:
        trials += 1
        _, canon_neg = canonicalize_switching_gauge(graph, cand)
        if not canon_neg or canon_neg in seen_gauges:
            continue
        seen_gauges.add(canon_neg)
        if is_gauge_equivalent_to_neg_base(graph, cand):
            continue

        # Fast untrusted float64 eigenvalue pre-filter (0 B GPU)
        a_np = np.zeros((graph.n, graph.n), dtype=np.float64)
        for u, v in edges:
            val = -1.0 if (u, v) in cand else 1.0
            a_np[u, v] = val
            a_np[v, u] = val
        eigs = np.linalg.eigvalsh(a_np)
        max_abs = float(np.max(np.abs(eigs)))
        if max_abs < best_eig:
            best_eig = max_abs
        if max_abs <= bound + 1e-9:
            # Exact-Q zero-float TCB certification!
            verdict = verify_ramanujan_lift_exact(graph, cand, degree=d)
            if verdict.ok:
                return LiftStepReceipt(
                    level=1,
                    base_n=graph.n,
                    lifted_n=2 * graph.n,
                    degree=d,
                    verdict=verdict,
                    negative_edges=tuple(sorted(cand)),
                    canonical_gauge_key=canon_neg,
                    max_new_eig_float=round(max_abs, 8),
                    ramanujan_bound_float=round(bound, 8),
                    trials=trials,
                )

    fail = VerificationVerdict(
        ok=False,
        pillar="FS4a",
        reason="ramanujan_search_exhausted",
        details={"graph": graph.name, "trials": trials, "best_eig": best_eig},
    )
    return LiftStepReceipt(
        level=1,
        base_n=graph.n,
        lifted_n=2 * graph.n,
        degree=d,
        verdict=fail,
        negative_edges=(),
        canonical_gauge_key=(),
        max_new_eig_float=best_eig,
        ramanujan_bound_float=round(bound, 8),
        trials=trials,
    )


def build_ramanujan_lift_tower(
    base_graph: GraphSpec,
    *,
    levels: int = 2,
    seed: int = 42,
) -> list[LiftStepReceipt]:
    """Certify a multi-step Bilu-Linial Ramanujan 2-lift tower from ``base_graph``."""
    receipts: list[LiftStepReceipt] = []
    curr = base_graph
    for lvl in range(1, levels + 1):
        step = search_ramanujan_2lift(curr, seed=seed + 101 * lvl, max_trials=500)
        receipts.append(
            LiftStepReceipt(
                level=lvl,
                base_n=step.base_n,
                lifted_n=step.lifted_n,
                degree=step.degree,
                verdict=step.verdict,
                negative_edges=step.negative_edges,
                canonical_gauge_key=step.canonical_gauge_key,
                max_new_eig_float=step.max_new_eig_float,
                ramanujan_bound_float=step.ramanujan_bound_float,
                trials=step.trials,
            )
        )
        if not step.verdict.ok:
            break
        curr = build_2lift_graph(curr, set(step.negative_edges), name=f"{base_graph.name}_L{lvl}")
    return receipts


def verify_hilbert_modular_tower_params(p: int, tower_depth: int) -> VerificationVerdict:
    """Verify exact arithmetic conditions of arXiv:2610.39485 Theorem 1 (``p == 1 (mod 17)``).

    Checks primality of ``p``, congruence ``p ≡ 1 (mod 17)``, regular degree ``d = p + 1``,
    exact integer Ramanujan threshold ``4(d - 1) = 4p``, and mod-``2^n`` index progression
    ``2^k`` for ``k = 1..tower_depth``.
    """
    if p < 2 or any(p % q == 0 for q in range(2, math.isqrt(p) + 1)):
        return VerificationVerdict(ok=False, pillar="FS4a", reason="p_not_prime")
    if p % 17 != 1:
        return VerificationVerdict(
            ok=False,
            pillar="FS4a",
            reason="hilbert_modular_congruence_failed",
            details={"p": p, "p_mod_17": p % 17},
        )
    if tower_depth < 1:
        return VerificationVerdict(ok=False, pillar="FS4a", reason="invalid_tower_depth")
    d = p + 1
    levels = [
        {"level": k, "index_mod_2k": 1 << k, "p_mod_2k": p % (1 << k)}
        for k in range(1, tower_depth + 1)
    ]
    return VerificationVerdict(
        ok=True,
        pillar="FS4a",
        reason="ok",
        exact_value=Fraction(4 * p),
        int_witness=d,
        details={
            "p": p,
            "degree": d,
            "p_mod_17": p % 17,
            "ramanujan_sq_bound": 4 * p,
            "tower_levels": levels,
        },
    )


def build_octahedron_complex() -> tuple[
    int, list[tuple[int, int]], list[tuple[int, int, int]], list[int]
]:
    """Return the exact 3-colorable octahedron 2D simplicial complex ``K_{2,2,2}``."""
    colors = [0, 0, 1, 1, 2, 2]
    edges = [(u, v) for u in range(6) for v in range(u + 1, 6) if colors[u] != colors[v]]
    triangles = [(a, b, c) for a in (0, 1) for b in (2, 3) for c in (4, 5)]
    return (6, edges, triangles, colors)


def verify_garland_link_complex(
    n_verts: int,
    edges: list[tuple[int, int]],
    triangles: list[tuple[int, int, int]],
    coloring: list[int],
    gamma: Fraction,
) -> VerificationVerdict:
    """Zero-float colorable 2D simplicial complex & Garland trickle-down verifier (FS4b / BUG4b).

    Checks:
    1. Proper 3-coloring on every edge and every triangle (all 3 colors present).
    2. Every triangle's boundary edges exist in ``edges``.
    3. Every vertex link ``lk(v)`` is connected and nonempty.
    4. Strict Garland threshold ``0 <= gamma < 1/2`` so ``lambda_2(X^(1)) <= gamma/(1-gamma) < 1``.
    """
    if len(coloring) != n_verts or any(c not in (0, 1, 2) for c in coloring):
        return VerificationVerdict(
            ok=False,
            pillar="BUG4b",
            reason="garland_colorability_or_gamma_breach",
            exact_value=gamma,
            details={"subreason": "invalid_3coloring_domain"},
        )
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    for u, v in edge_set:
        if coloring[u] == coloring[v]:
            return VerificationVerdict(
                ok=False,
                pillar="BUG4b",
                reason="garland_colorability_or_gamma_breach",
                exact_value=gamma,
                details={"subreason": "monochromatic_edge", "edge": [u, v]},
            )
    for a, b, c in triangles:
        if len({coloring[a], coloring[b], coloring[c]}) != 3:
            return VerificationVerdict(
                ok=False,
                pillar="BUG4b",
                reason="garland_colorability_or_gamma_breach",
                exact_value=gamma,
                details={"subreason": "non_rainbow_triangle", "triangle": [a, b, c]},
            )
        for u, v in ((a, b), (b, c), (a, c)):
            if (min(u, v), max(u, v)) not in edge_set:
                return VerificationVerdict(
                    ok=False,
                    pillar="BUG4b",
                    reason="garland_missing_boundary_edge",
                    exact_value=gamma,
                )

    # Check every vertex link lk(v) is connected and nonempty
    for v in range(n_verts):
        link_edges: list[tuple[int, int]] = []
        link_verts: set[int] = set()
        for a, b, c in triangles:
            tri = (a, b, c)
            if v in tri:
                others = [x for x in tri if x != v]
                link_verts.update(others)
                link_edges.append((min(others[0], others[1]), max(others[0], others[1])))
        if not link_verts:
            return VerificationVerdict(
                ok=False,
                pillar="BUG4b",
                reason="garland_empty_vertex_link",
                exact_value=gamma,
                details={"vertex": v},
            )
        # BFS connectivity of link
        ladj: dict[int, set[int]] = {u: set() for u in link_verts}
        for u, w in link_edges:
            ladj[u].add(w)
            ladj[w].add(u)
        start = min(link_verts)
        seen: set[int] = {start}
        dq: deque[int] = deque([start])
        while dq:
            cur = dq.popleft()
            for nb in ladj[cur]:
                if nb not in seen:
                    seen.add(nb)
                    dq.append(nb)
        if len(seen) != len(link_verts):
            return VerificationVerdict(
                ok=False,
                pillar="BUG4b",
                reason="garland_disconnected_vertex_link",
                exact_value=gamma,
                details={"vertex": v},
            )

    # Strict Garland threshold check 0 <= gamma < 1/2
    if gamma < 0 or gamma >= Fraction(1, 2):
        return VerificationVerdict(
            ok=False,
            pillar="BUG4b",
            reason="garland_colorability_or_gamma_breach",
            exact_value=Fraction(1) - Fraction(2) * gamma,
            int_witness=0,
            details={"gamma": str(gamma), "threshold": "1/2"},
        )

    trickle_bound = gamma / (Fraction(1) - gamma)
    gap_margin = Fraction(1) - Fraction(2) * gamma
    return VerificationVerdict(
        ok=True,
        pillar="FS4b",
        reason="ok",
        exact_value=trickle_bound,
        int_witness=n_verts,
        details={
            "n_verts": n_verts,
            "n_triangles": len(triangles),
            "gamma": str(gamma),
            "trickle_lam2_upper": str(trickle_bound),
            "spectral_gap_margin": str(gap_margin),
        },
    )


def serialize_lift_receipt(receipt: LiftStepReceipt) -> dict[str, Any]:
    return {
        "level": receipt.level,
        "base_n": receipt.base_n,
        "lifted_n": receipt.lifted_n,
        "degree": receipt.degree,
        "ok": receipt.verdict.ok,
        "neg_edge_count": len(receipt.negative_edges),
        "canonical_neg_count": len(receipt.canonical_gauge_key),
        "max_new_eig_float": receipt.max_new_eig_float,
        "ramanujan_bound_float": receipt.ramanujan_bound_float,
        "trials": receipt.trials,
    }
