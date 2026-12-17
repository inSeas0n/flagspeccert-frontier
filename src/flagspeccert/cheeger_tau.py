"""Pillar 5 (FS5a / FS5b + Compositional Gate + BUG5a / BUG5b): Second-Gap tau-Cheeger.

Zero-float exact rational verification for arXiv:2606.08061:
- FS5a: Exact two-sided spectral gap ``tau = max(1 - lam_2, lam_n - 1)`` and
  unconditional bipartite signature ``lam_n = 2 => tau = 1`` via exact BFS 2-coloring.
- FS5b: Cleared-denominator and exact rational Theorem 1 cut-Rayleigh lower bound:
  ``cheegerCutRhs(G, S) = (vol V / vol Sbar) * ((1 / vol S) sum_w e(w,S)^2 / deg w)
  - vol S / vol Sbar <= tau^2``, sharp equality ``= 1`` on C4 with ``S = {0, 2}``.
- BUG5a / BUG5b: Fail-closed rejection of naive ``1 - lam_2`` reporting on bipartite
  graphs, dropped ``-vol(S)/vol(Sbar)`` orthogonalization terms, and empty/full cuts.
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
from typing import Any

import numpy as np

from .ir import GraphSpec, VerificationVerdict


def tau_max_exact(lam2: Fraction, lam_n: Fraction) -> Fraction:
    """Exact endpoint formula ``tau = max(1 - lam_2, lam_n - 1)`` (Proposition 1)."""
    left = Fraction(1) - lam2
    right = lam_n - Fraction(1)
    return right if left <= right else left


def is_bipartite_exact(graph: GraphSpec) -> tuple[bool, list[int]]:
    """Exact BFS 2-coloring returning ``(is_bipartite, color_0_or_1)``."""
    adj = graph.adj_sets()
    color = [-1] * graph.n
    for start in range(graph.n):
        if color[start] != -1:
            continue
        color[start] = 0
        q: deque[int] = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return (False, [])
    return (True, color)


def exact_cut_rayleigh_rhs(
    graph: GraphSpec,
    cut_vertices: set[int] | list[int],
) -> tuple[Fraction, dict[str, Any]]:
    """Compute exact ``Fraction`` Theorem 1 cut-Rayleigh lower bound ``cheegerCutRhs``.

    Matches ``FlagSpecCert.CheegerTau.cheegerCutRhs`` bit-for-bit.
    """
    cut = set(cut_vertices)
    degs = graph.degrees()
    if graph.n == 0 or any(d <= 0 for d in degs):
        raise ValueError("Graph has isolated vertices (deg = 0); normalized Laplacian undefined")
    vol_s = sum(degs[v] for v in range(graph.n) if v in cut)
    vol_v = sum(degs)
    vol_sbar = vol_v - vol_s
    if vol_s <= 0 or vol_sbar <= 0:
        raise ValueError("Cut must be nontrivial (vol(S) > 0 and vol(Sbar) > 0)")

    adj = graph.adj_sets()
    quad_sum = Fraction(0)
    for w in range(graph.n):
        e_ws = sum(1 for nb in adj[w] if nb in cut)
        quad_sum += Fraction(e_ws * e_ws, degs[w])

    rhs = Fraction(vol_v, vol_sbar) * (Fraction(1, vol_s) * quad_sum) - Fraction(vol_s, vol_sbar)
    meta = {
        "vol_v": vol_v,
        "vol_s": vol_s,
        "vol_sbar": vol_sbar,
        "quad_sum": str(quad_sum),
        "rhs": str(rhs),
    }
    return (rhs, meta)


def broken_cut_rayleigh_rhs(
    graph: GraphSpec,
    cut_vertices: set[int] | list[int],
) -> Fraction:
    """BUG5b formula omitting the ``-vol(S)/vol(Sbar)`` orthogonalization term."""
    cut = set(cut_vertices)
    degs = graph.degrees()
    vol_s = sum(degs[v] for v in range(graph.n) if v in cut)
    vol_v = sum(degs)
    vol_sbar = vol_v - vol_s
    adj = graph.adj_sets()
    quad_sum = Fraction(0)
    for w in range(graph.n):
        e_ws = sum(1 for nb in adj[w] if nb in cut)
        quad_sum += Fraction(e_ws * e_ws, degs[w])
    return Fraction(vol_v, vol_sbar) * (Fraction(1, vol_s) * quad_sum)


def verify_tau_report(
    graph: GraphSpec,
    claimed_tau: Fraction,
    *,
    lam2: Fraction | None = None,
    lam_n: Fraction | None = None,
) -> VerificationVerdict:
    """Verify claimed spectral gap ``tau`` against exact Proposition 1 & bipartite guard (FS5a)."""
    is_bip, _ = is_bipartite_exact(graph)
    if is_bip and graph.num_edges > 0:
        if claimed_tau < Fraction(1):
            return VerificationVerdict(
                ok=False,
                pillar="BUG5a",
                reason="bipartite_tau_underestimate",
                exact_value=claimed_tau,
                int_witness=0,
                details={
                    "graph": graph.name,
                    "is_bipartite": True,
                    "claimed_tau": str(claimed_tau),
                    "required_tau": "1",
                },
            )
    if lam2 is not None and lam_n is not None:
        true_tau = tau_max_exact(lam2, lam_n)
        if claimed_tau != true_tau:
            return VerificationVerdict(
                ok=False,
                pillar="BUG5a",
                reason="bipartite_tau_underestimate" if claimed_tau < true_tau else "tau_mismatch",
                exact_value=claimed_tau,
                int_witness=0,
                details={
                    "claimed_tau": str(claimed_tau),
                    "true_tau": str(true_tau),
                    "lam2": str(lam2),
                    "lam_n": str(lam_n),
                },
            )
    return VerificationVerdict(
        ok=True,
        pillar="FS5a",
        reason="ok",
        exact_value=claimed_tau,
        int_witness=1 if is_bip else 0,
        details={"graph": graph.name, "is_bipartite": is_bip, "tau": str(claimed_tau)},
    )


def verify_cheeger_cut_bound(
    graph: GraphSpec,
    cut_vertices: set[int] | list[int],
    claimed_tau: Fraction,
    *,
    claimed_rhs: Fraction | None = None,
) -> VerificationVerdict:
    """Zero-float exact Theorem 1 cut-Rayleigh verifier (FS5b / BUG5b)."""
    cut = set(cut_vertices)
    degs = graph.degrees()
    if graph.n < 2 or any(d <= 0 for d in degs):
        return VerificationVerdict(
            ok=False,
            pillar="BUG5b",
            reason="isolated_vertex_or_trivial_graph",
            exact_value=Fraction(0),
        )
    vol_s = sum(degs[v] for v in range(graph.n) if v in cut)
    vol_v = sum(degs)
    vol_sbar = vol_v - vol_s
    if vol_s <= 0 or vol_sbar <= 0:
        return VerificationVerdict(
            ok=False,
            pillar="BUG5b",
            reason="cheeger_empty_cut_rejected",
            exact_value=Fraction(0),
            int_witness=0,
            details={"vol_s": vol_s, "vol_sbar": vol_sbar},
        )

    rhs, meta = exact_cut_rayleigh_rhs(graph, cut)
    if claimed_rhs is not None and claimed_rhs != rhs:
        return VerificationVerdict(
            ok=False,
            pillar="BUG5b",
            reason="cheeger_cut_formula_mismatch",
            exact_value=claimed_rhs,
            int_witness=int(claimed_rhs.numerator // claimed_rhs.denominator)
            if claimed_rhs >= 0
            else 0,
            details={"claimed_rhs": str(claimed_rhs), "exact_rhs": str(rhs), **meta},
        )

    tau_sq = claimed_tau * claimed_tau
    if rhs > tau_sq:
        return VerificationVerdict(
            ok=False,
            pillar="BUG5a",
            reason="cheeger_cut_lower_bound_exceeds_tau_sq",
            exact_value=rhs,
            int_witness=vol_s,
            details={"rhs": str(rhs), "tau_sq": str(tau_sq), **meta},
        )

    return VerificationVerdict(
        ok=True,
        pillar="FS5b",
        reason="ok",
        exact_value=rhs,
        int_witness=vol_s,
        details={"graph": graph.name, "tau": str(claimed_tau), "tau_sq": str(tau_sq), **meta},
    )


def compute_normalized_laplacian_spectrum_float(graph: GraphSpec) -> dict[str, Any]:
    """Untrusted float64 normalized Laplacian spectrum ``0 = lam_1 <= ... <= lam_n <= 2``."""
    degs = graph.degrees()
    if graph.n < 2 or any(d <= 0 for d in degs):
        return {"ok": False, "reason": "isolated_vertex"}
    n = graph.n
    d_inv_sqrt = np.array([1.0 / np.sqrt(float(d)) for d in degs], dtype=np.float64)
    lap = np.eye(n, dtype=np.float64)
    for u, v in graph.edges:
        w = -d_inv_sqrt[u] * d_inv_sqrt[v]
        lap[u, v] = w
        lap[v, u] = w
    eigs, vecs = np.linalg.eigh(lap)
    lam2 = float(eigs[1])
    lam_n = float(eigs[-1])
    tau = max(1.0 - lam2, lam_n - 1.0)
    return {
        "ok": True,
        "lam1": float(eigs[0]),
        "lam2": lam2,
        "lam_n": lam_n,
        "tau_float": tau,
        "fiedler_vec": vecs[:, 1],
        "top_vec": vecs[:, -1],
    }


def find_certified_cheeger_cut(graph: GraphSpec) -> dict[str, Any]:
    """Find a high-leverage nontrivial cut and certify its exact-Q cut-Rayleigh lower bound."""
    is_bip, colors = is_bipartite_exact(graph)
    spec = compute_normalized_laplacian_spectrum_float(graph)
    if not spec.get("ok"):
        return {"ok": False, "reason": spec.get("reason", "invalid_graph")}

    candidate_cuts: list[tuple[str, set[int]]] = []
    if is_bip:
        part0 = {i for i, c in enumerate(colors) if c == 0}
        if 0 < len(part0) < graph.n:
            candidate_cuts.append(("bipartite_part0", part0))

    # Spectral sweep cuts on Fiedler (second smallest) and top eigenvector (largest)
    for tag, vec_key in (("fiedler_sweep", "fiedler_vec"), ("top_eig_sweep", "top_vec")):
        vec = spec[vec_key]
        order = [int(i) for i in np.argsort(vec)]
        # Evaluate median split and sign split
        mid = len(order) // 2
        if 0 < mid < graph.n:
            candidate_cuts.append((f"{tag}_half", set(order[:mid])))
        pos_set = {int(i) for i in range(graph.n) if vec[i] >= 0.0}
        if 0 < len(pos_set) < graph.n:
            candidate_cuts.append((f"{tag}_sign", pos_set))

    best_rhs = Fraction(-1)
    best_name = ""
    best_meta: dict[str, Any] = {}
    best_cut: set[int] = set()
    for cname, cset in candidate_cuts:
        rhs, meta = exact_cut_rayleigh_rhs(graph, cset)
        if rhs > best_rhs:
            best_rhs = rhs
            best_name = cname
            best_meta = meta
            best_cut = cset

    # Certify exact lower bound against exact tau = 1 (if bipartite) or rational upper bound on tau
    tau_exact_upper = (
        Fraction(1) if is_bip else Fraction(int(np.ceil(spec["tau_float"] * 10000)) + 1, 10000)
    )
    verdict = verify_cheeger_cut_bound(graph, best_cut, tau_exact_upper)
    return {
        "ok": verdict.ok,
        "graph": graph.name,
        "n": graph.n,
        "edges": graph.num_edges,
        "is_bipartite": is_bip,
        "lam2_float": round(float(spec["lam2"]), 8),
        "lam_n_float": round(float(spec["lam_n"]), 8),
        "tau_float": round(float(spec["tau_float"]), 8),
        "tau_exact_upper": str(tau_exact_upper),
        "best_cut_strategy": best_name,
        "cut_size": len(best_cut),
        "exact_cut_rayleigh_rhs": str(best_rhs),
        "exact_cut_rayleigh_float": round(float(best_rhs), 8),
        "meta": best_meta,
    }
