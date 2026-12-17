"""Pillar 3 (FS3a / FS3b + BUG3a / BUG3b): Exact Rational Lovasz-Theta Dual SDPs.

Implements the hybrid architecture of arXiv:2609.30064:
- Untrusted discovery (``synthesize_lovasz_dual_clarabel``): solves the dual
  Lovasz-Theta SDP ``min { lam : lam I_n - M >= 0, M_ij = 1 on diag/non-edges }``
  in Clarabel float64 (0 B GPU), then rationalizes free edge entries to bounded
  denominators and escalates a rational diagonal margin ``delta`` until the
  zero-float exact-Q TCB accepts.
- Trusted verification (``verify_lovasz_dual_exact``, ``verify_lovasz_weak_duality_exact``):
  ZERO floating-point arithmetic; checks exact symmetry ``M = M^T``, exact
  ``M[i][j] = 1`` on every diagonal and non-edge, and exact ``Fraction`` ``LDL^T``
  on ``lam I_n - M`` with ``D >= 0``.
"""

from __future__ import annotations

import math
import random
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import clarabel
import numpy as np
from scipy import sparse

from .ir import DEFAULT_MAX_DEN_BITS, GraphSpec, VerificationVerdict, check_denom_cap
from .rat_ldlt import (
    RatMatrix,
    RatVector,
    exact_ldlt_factor,
    find_asymmetry,
    frob_inner_exact,
    verify_ldlt_exact,
)


@dataclass(frozen=True)
class LovaszSynthesisReceipt:
    """Receipt from Clarabel float64 discovery -> exact-Q LDL^T certification."""

    verdict: VerificationVerdict
    lam_float: float
    lam_rat: Fraction | None
    margin_gap: float | None
    dual_matrix: RatMatrix | None
    lower: RatMatrix | None
    diag: RatVector | None
    max_den_bits: int
    clarabel_ms: float
    exact_verify_ms: float
    attempts: int


def cycle_graph(n: int) -> GraphSpec:
    """Construct the cycle graph ``C_n``."""
    return GraphSpec(name=f"C{n}", n=n, edges=tuple((i, (i + 1) % n) for i in range(n)))


def complete_graph(n: int) -> GraphSpec:
    """Construct the complete graph ``K_n``."""
    edges = tuple((i, j) for i in range(n) for j in range(i + 1, n))
    return GraphSpec(name=f"K{n}", n=n, edges=edges)


def petersen_graph() -> GraphSpec:
    """Construct the 10-vertex 3-regular Petersen graph."""
    outer = [(i, (i + 1) % 5) for i in range(5)]
    inner = [(5 + i, 5 + ((i + 2) % 5)) for i in range(5)]
    spokes = [(i, 5 + i) for i in range(5)]
    return GraphSpec(name="petersen_10", n=10, edges=tuple(outer + inner + spokes))


def paley_graph(p: int) -> GraphSpec:
    """Construct the Paley graph on ``F_p`` (``p ≡ 1 (mod 4)`` prime)."""
    if p % 4 != 1:
        raise ValueError(f"Paley graph requires p ≡ 1 (mod 4), got {p}")
    quad_res = {(x * x) % p for x in range(1, p)}
    edges = tuple((u, v) for u in range(p) for v in range(u + 1, p) if (v - u) % p in quad_res)
    return GraphSpec(name=f"paley_{p}", n=p, edges=edges)


def erdos_renyi_graph(n: int, p: float = 0.5, *, seed: int = 42) -> GraphSpec:
    """Deterministic Erdos-Renyi ``G(n, p)`` random graph."""
    rng = random.Random(seed)
    edges = tuple((u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p)
    return GraphSpec(name=f"G_{n}_{p}_s{seed}", n=n, edges=edges)


def build_c5_canonical_dual() -> tuple[GraphSpec, Fraction, RatMatrix]:
    """Return the exact rational C5 Lovasz-Theta certificate ``a = -3/8, lam = 9/4``."""
    g = cycle_graph(5)
    adj = g.adj_matrix_bool()
    a = Fraction(-3, 8)
    m = [[a if adj[i][j] else Fraction(1) for j in range(5)] for i in range(5)]
    return (g, Fraction(9, 4), m)


def verify_lovasz_dual_exact(
    graph: GraphSpec,
    lam: Fraction,
    dual_m: RatMatrix,
    *,
    lower: RatMatrix | None = None,
    diag: RatVector | None = None,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> VerificationVerdict:
    """Zero-float exact rational Lovasz-Theta dual verifier (FS3a / BUG3a / BUG3b)."""
    n = graph.n
    if len(dual_m) != n or any(len(row) != n for row in dual_m):
        return VerificationVerdict(ok=False, pillar="BUG3b", reason="dimension_mismatch")

    ok_lam, lam_msg = check_denom_cap(lam, max_den_bits=max_den_bits)
    if not ok_lam:
        return VerificationVerdict(ok=False, pillar="BUG3b", reason=f"lam_{lam_msg}")

    asym = find_asymmetry(dual_m)
    if asym is not None:
        return VerificationVerdict(
            ok=False,
            pillar="BUG3b",
            reason="lovasz_asymmetry_fail",
            exact_value=dual_m[asym[0]][asym[1]],
            int_witness=0,
            details={"asymmetry_index": [asym[0], asym[1]]},
        )

    adj = graph.adj_matrix_bool()
    for i in range(n):
        for j in range(n):
            ok_cap, cap_msg = check_denom_cap(dual_m[i][j], max_den_bits=max_den_bits)
            if not ok_cap:
                return VerificationVerdict(
                    ok=False,
                    pillar="BUG3b",
                    reason=f"matrix_{cap_msg}",
                    details={"index": [i, j]},
                )
            if not adj[i][j] and dual_m[i][j] != 1:
                return VerificationVerdict(
                    ok=False,
                    pillar="BUG3a",
                    reason="lovasz_nonedge_constraint_breach",
                    exact_value=dual_m[i][j],
                    int_witness=j,
                    details={"breach_index": [i, j], "entry": str(dual_m[i][j])},
                )

    defect: RatMatrix = [
        [(lam if i == j else Fraction(0)) - dual_m[i][j] for j in range(n)] for i in range(n)
    ]
    if lower is not None and diag is not None:
        ldlt = verify_ldlt_exact(defect, lower, diag, max_den_bits=max_den_bits)
    else:
        ldlt = exact_ldlt_factor(defect, max_den_bits=max_den_bits)

    if not ldlt.ok:
        return VerificationVerdict(
            ok=False,
            pillar="BUG3b",
            reason="exact_rational_ldlt_or_symmetry_fail",
            exact_value=ldlt.failing_pivot,
            int_witness=0,
            details={
                "ldlt_reason": ldlt.reason,
                "failing_index": ldlt.failing_index,
                "failing_pivot": str(ldlt.failing_pivot)
                if ldlt.failing_pivot is not None
                else None,
                "counterexample_quad": str(ldlt.counterexample_quad)
                if ldlt.counterexample_quad is not None
                else None,
            },
        )

    alpha_upper = int(lam.numerator // lam.denominator) if lam >= 0 else 0
    return VerificationVerdict(
        ok=True,
        pillar="FS3a",
        reason="ok",
        exact_value=lam,
        int_witness=alpha_upper,
        details={
            "graph": graph.name,
            "n": n,
            "lam": str(lam),
            "alpha_upper_floor": alpha_upper,
            "max_den_bits": ldlt.max_den_bits,
        },
    )


def verify_lovasz_weak_duality_exact(
    graph: GraphSpec,
    lam: Fraction,
    dual_m: RatMatrix,
    primal_x: RatMatrix,
    *,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> VerificationVerdict:
    """Verify exact primal-dual weak duality ``<J, X> <= lam`` with zero floats (FS3b)."""
    dual_v = verify_lovasz_dual_exact(graph, lam, dual_m, max_den_bits=max_den_bits)
    if not dual_v.ok:
        return dual_v
    n = graph.n
    if len(primal_x) != n or any(len(r) != n for r in primal_x):
        return VerificationVerdict(ok=False, pillar="FS3b", reason="primal_dimension_mismatch")
    tr_x = sum((primal_x[i][i] for i in range(n)), Fraction(0))
    if tr_x != 1:
        return VerificationVerdict(ok=False, pillar="FS3b", reason="primal_trace_not_one")
    adj = graph.adj_matrix_bool()
    for i in range(n):
        for j in range(n):
            if adj[i][j] and primal_x[i][j] != 0:
                return VerificationVerdict(
                    ok=False,
                    pillar="FS3b",
                    reason="primal_edge_nonzero",
                    details={"edge": [i, j]},
                )
    ldlt_x = exact_ldlt_factor(primal_x, max_den_bits=max_den_bits)
    if not ldlt_x.ok:
        return VerificationVerdict(ok=False, pillar="BUG3b", reason=f"primal_{ldlt_x.reason}")
    ones = [[Fraction(1)] * n for _ in range(n)]
    primal_obj = frob_inner_exact(ones, primal_x)
    ok = primal_obj <= lam
    return VerificationVerdict(
        ok=ok,
        pillar="FS3b",
        reason="ok" if ok else "weak_duality_violated",
        exact_value=lam - primal_obj,
        int_witness=int(lam.numerator // lam.denominator),
        details={"primal_obj": str(primal_obj), "dual_lam": str(lam)},
    )


def _solve_clarabel_dual_lovasz_float(graph: GraphSpec) -> tuple[float, list[list[float]], float]:
    """Untrusted Clarabel float64 solver for ``min lam s.t. lam I - M >= 0``."""
    t0 = time.perf_counter()
    n = graph.n
    edges = list(graph.edges)
    num_e = len(edges)
    # Decision vector z = [lam, m_e0, m_e1, ..., m_{e_{num_e - 1}}]
    num_vars = 1 + num_e
    edge_idx: dict[tuple[int, int], int] = {e: idx for idx, e in enumerate(edges)}

    # Clarabel PSDTriangleConeT uses upper-triangular column-major svec scaling:
    # diagonal entries scaled by 1, strict upper-triangular entries (i < j) scaled by sqrt(2).
    # Cone constraint: A z + s = b, s in PSDTriangleConeT(n)  <=>  b - A z = lam I - M >= 0.
    # For (i == j): s_diag = lam - 1  => b_row = -1, A[row, 0] = -1
    # For (i < j) edge e: s_ij = sqrt(2) * (-m_e) => b_row = 0, A[row, 1 + idx] = +sqrt(2)
    # For (i < j) non-edge: s_ij = sqrt(2) * (-1) => b_row = -sqrt(2)
    sqrt2 = math.sqrt(2.0)
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    b_list: list[float] = []

    row = 0
    for j in range(n):
        for i in range(j + 1):
            if i == j:
                b_list.append(-1.0)
                rows.append(row)
                cols.append(0)
                vals.append(-1.0)
            elif (i, j) in edge_idx:
                b_list.append(0.0)
                rows.append(row)
                cols.append(1 + edge_idx[(i, j)])
                vals.append(sqrt2)
            else:
                b_list.append(-sqrt2)
            row += 1

    p_mat = sparse.csc_matrix((num_vars, num_vars), dtype=np.float64)
    q_vec = np.zeros(num_vars, dtype=np.float64)
    q_vec[0] = 1.0
    a_mat = sparse.csc_matrix((vals, (rows, cols)), shape=(row, num_vars), dtype=np.float64)
    b_vec = np.array(b_list, dtype=np.float64)

    clarabel_api: Any = clarabel
    settings = clarabel_api.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-11
    settings.tol_gap_rel = 1e-11
    settings.tol_feas = 1e-11
    settings.max_iter = 200

    cones = [clarabel_api.PSDTriangleConeT(n)]
    solver = clarabel_api.DefaultSolver(p_mat, q_vec, a_mat, b_vec, cones, settings)
    sol = solver.solve()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    lam_flt = float(sol.x[0])
    m_flt = [[1.0] * n for _ in range(n)]
    for (u, v), idx in edge_idx.items():
        val = float(sol.x[1 + idx])
        m_flt[u][v] = val
        m_flt[v][u] = val
    return (lam_flt, m_flt, elapsed_ms)


def synthesize_lovasz_dual_clarabel(
    graph: GraphSpec,
    *,
    max_den: int = 10_000,
    margin_ladder: tuple[Fraction, ...] = (
        Fraction(0),
        Fraction(1, 10_000),
        Fraction(1, 1_000),
        Fraction(1, 200),
        Fraction(1, 50),
        Fraction(1, 10),
        Fraction(1, 2),
    ),
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> LovaszSynthesisReceipt:
    """Hybrid Clarabel discovery -> bounded-denom rationalization -> exact-Q LDL^T certifier."""
    lam_flt, m_flt, clarabel_ms = _solve_clarabel_dual_lovasz_float(graph)
    n = graph.n

    # Rationalize ONLY free edge entries; lock diagonal & non-edges to exact 1!
    # For larger graphs (n >= 20), keep edge denominators compact (<= 1000) for fast LDL^T.
    eff_den = min(max_den, 1_000) if n >= 20 else max_den
    m_rat: RatMatrix = [[Fraction(1)] * n for _ in range(n)]
    for u, v in graph.edges:
        q = Fraction(m_flt[u][v]).limit_denominator(eff_den)
        m_rat[u][v] = q
        m_rat[v][u] = q

    t_ver = time.perf_counter()
    attempts = 0
    # Estimate tight float64 spectral shift of the rationalized matrix M_rat to jump directly
    # to the smallest certified exact rational lambda without wasting trials!
    m_rat_np = np.array(
        [[float(m_rat[i][j]) for j in range(n)] for i in range(n)], dtype=np.float64
    )
    lam_min_rat = float(np.max(np.linalg.eigvalsh(m_rat_np)))

    base_lam_candidates: list[Fraction] = []
    nearest_int = round(lam_min_rat)
    if abs(lam_min_rat - nearest_int) < 1e-6 and nearest_int >= 1:
        base_lam_candidates.append(Fraction(nearest_int))
    for q_den in (4, 8, 100, eff_den):
        num_ceil = math.ceil(lam_min_rat * q_den - 1e-12)
        base_lam_candidates.append(Fraction(num_ceil, q_den))

    tried: set[Fraction] = set()
    candidates: list[Fraction] = []
    for base in base_lam_candidates:
        for delta in margin_ladder:
            cand = base + delta
            if cand not in tried:
                tried.add(cand)
                candidates.append(cand)
    candidates.sort()

    for cand_lam in candidates:
        attempts += 1
        defect: RatMatrix = [
            [(cand_lam if i == j else Fraction(0)) - m_rat[i][j] for j in range(n)]
            for i in range(n)
        ]
        ldlt = exact_ldlt_factor(defect, max_den_bits=max_den_bits)
        if ldlt.ok:
            verdict = verify_lovasz_dual_exact(
                graph,
                cand_lam,
                m_rat,
                lower=ldlt.lower,
                diag=ldlt.diag,
                max_den_bits=max_den_bits,
            )
            if verdict.ok:
                verify_ms = (time.perf_counter() - t_ver) * 1000.0
                return LovaszSynthesisReceipt(
                    verdict=verdict,
                    lam_float=lam_flt,
                    lam_rat=cand_lam,
                    margin_gap=float(cand_lam) - lam_flt,
                    dual_matrix=m_rat,
                    lower=ldlt.lower,
                    diag=ldlt.diag,
                    max_den_bits=ldlt.max_den_bits,
                    clarabel_ms=round(clarabel_ms, 3),
                    exact_verify_ms=round(verify_ms, 3),
                    attempts=attempts,
                )

    verify_ms = (time.perf_counter() - t_ver) * 1000.0
    fail_verdict = VerificationVerdict(
        ok=False,
        pillar="BUG3b",
        reason="lovasz_rationalization_exhausted",
        details={"graph": graph.name, "lam_float": lam_flt, "attempts": attempts},
    )
    return LovaszSynthesisReceipt(
        verdict=fail_verdict,
        lam_float=lam_flt,
        lam_rat=None,
        margin_gap=None,
        dual_matrix=m_rat,
        lower=None,
        diag=None,
        max_den_bits=0,
        clarabel_ms=round(clarabel_ms, 3),
        exact_verify_ms=round(verify_ms, 3),
        attempts=attempts,
    )


def has_independent_set_of_size(graph: GraphSpec, subset: list[int]) -> bool:
    """Exact check that ``subset`` is an independent set of ``graph``."""
    adj = graph.adj_matrix_bool()
    for idx_a, u in enumerate(subset):
        for v in subset[idx_a + 1 :]:
            if adj[u][v]:
                return False
    return True


def serialize_lovasz_receipt(receipt: LovaszSynthesisReceipt) -> dict[str, Any]:
    """Compact JSON-safe summary of a Lovasz-Theta synthesis receipt."""
    return {
        "ok": receipt.verdict.ok,
        "graph": receipt.verdict.details.get("graph"),
        "n": receipt.verdict.details.get("n"),
        "lam_float": round(receipt.lam_float, 8),
        "lam_rat": str(receipt.lam_rat) if receipt.lam_rat is not None else None,
        "alpha_upper_floor": receipt.verdict.int_witness,
        "margin_gap": round(receipt.margin_gap, 8) if receipt.margin_gap is not None else None,
        "max_den_bits": receipt.max_den_bits,
        "clarabel_ms": receipt.clarabel_ms,
        "exact_verify_ms": receipt.exact_verify_ms,
        "attempts": receipt.attempts,
    }
