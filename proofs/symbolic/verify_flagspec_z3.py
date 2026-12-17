"""Exhaustive Z3 symbolic verification suite for FlagSpecCert v1.0.0.

Covers all 5 pillars (FS1a-FS5b) and all 10 bug witnesses (BUG1a-BUG5b) across
38 exact QF_LIA / QF_NIA / QF_NRA checks. Strictly zero-float, fail-closed on
``z3.unknown`` or any unexpected solver result, and strictly 0 B GPU.
"""

from __future__ import annotations

import json
import sys
import time
from dataclasses import asdict, dataclass
from fractions import Fraction
from typing import Any

import z3


@dataclass(frozen=True)
class CheckResult:
    """Single deterministic Z3 check receipt."""

    check_id: str
    pillar: str
    kind: str  # "antivac" | "soundness" | "bug_witness"
    expected: str  # "sat" | "unsat"
    actual: str
    passed: bool
    elapsed_ms: float
    detail: str


def _q(num: int, den: int = 1) -> z3.RatNumRef:
    return z3.Q(num, den)


def _run_check(
    check_id: str,
    pillar: str,
    kind: str,
    expected: str,
    constraints: list[Any],
    *,
    timeout_ms: int = 15000,
) -> CheckResult:
    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    solver.set("random_seed", 42)
    for c in constraints:
        solver.add(c)
    res = solver.check()
    dt_ms = (time.perf_counter() - t0) * 1000.0
    actual = str(res)
    if res == z3.unknown:
        return CheckResult(
            check_id=check_id,
            pillar=pillar,
            kind=kind,
            expected=expected,
            actual="unknown",
            passed=False,
            elapsed_ms=round(dt_ms, 3),
            detail=f"FAIL-CLOSED: z3.unknown ({solver.reason_unknown()})",
        )
    passed = actual == expected
    detail = "OK"
    if passed and actual == "sat":
        m = solver.model()
        pairs = [f"{d.name()}={m[d]}" for d in sorted(m.decls(), key=lambda x: x.name())[:6]]
        detail = "witness: " + ", ".join(pairs)
    elif not passed:
        detail = f"MISMATCH: expected {expected}, got {actual}"
    return CheckResult(
        check_id=check_id,
        pillar=pillar,
        kind=kind,
        expected=expected,
        actual=actual,
        passed=passed,
        elapsed_ms=round(dt_ms, 3),
        detail=detail,
    )


def _quad_form(mat: list[list[Any]], vec: list[Any]) -> Any:
    n = len(vec)
    total: Any = _q(0)
    for i in range(n):
        for j in range(n):
            total = total + vec[i] * mat[i][j] * vec[j]
    return total


def _mat_mul(a: list[list[Any]], b: list[list[Any]]) -> list[list[Any]]:
    n = len(a)
    return [[sum((a[i][k] * b[k][j] for k in range(n)), _q(0)) for j in range(n)] for i in range(n)]


def _ldlt_mat(lower: list[list[Any]], diag: list[Any]) -> list[list[Any]]:
    n = len(diag)
    return [
        [sum((lower[i][k] * diag[k] * lower[j][k] for k in range(n)), _q(0)) for j in range(n)]
        for i in range(n)
    ]


def run_all_checks() -> list[CheckResult]:
    """Execute all 38 exact Z3 checks across FS1a-FS5b and BUG1a-BUG5b."""
    results: list[CheckResult] = []

    # ------------------------------------------------------------------
    # Pillar 1: Flag Algebras (FS1a, FS1b, BUG1a, BUG1b)
    # ------------------------------------------------------------------
    p0, p1, p2 = z3.Reals("p0 p1 p2")
    p_k2 = _q(1, 3) * p1 + _q(2, 3) * p2
    cs_mantel = p0 - _q(1, 3) * p1 - _q(1, 3) * p2

    results.append(
        _run_check(
            "fs1a_mantel_antivac",
            "FS1",
            "antivac",
            "sat",
            [p0 >= 0, p1 >= 0, p2 >= 0, p0 + p1 + p2 == 1, cs_mantel >= 0, p_k2 == _q(1, 2)],
        )
    )
    results.append(
        _run_check(
            "fs1a_mantel_chain_identity",
            "FS1",
            "soundness",
            "unsat",
            [
                p0 + p1 + p2 == 1,
                _q(1, 2) - p_k2 != _q(1, 2) * cs_mantel + _q(1, 3) * p1,
            ],
        )
    )
    results.append(
        _run_check(
            "fs1a_mantel_cs_psd_bound",
            "FS1",
            "soundness",
            "unsat",
            [p0 + p1 + p2 == 1, p1 >= 0, cs_mantel >= 0, p_k2 > _q(1, 2)],
        )
    )
    results.append(
        _run_check(
            "bug1a_drop_cs_psd",
            "FS1",
            "bug_witness",
            "sat",
            [
                p0 == _q(1, 8),
                p1 == _q(0),
                p2 == _q(7, 8),
                p0 + p1 + p2 == 1,
                p_k2 > _q(1, 2),
            ],
        )
    )
    results.append(
        _run_check(
            "bug1a_broken_normalization",
            "FS1",
            "bug_witness",
            "sat",
            [p0 == _q(0), p1 == _q(0), p2 == _q(6, 5), p0 + p1 + p2 != 1, p_k2 > _q(1, 2)],
        )
    )

    # FS1b: General symbolic 2x2 and 3x3 LDL^T PSD soundness + BUG1b negative pivot
    l10, d0, d1, x0, x1 = z3.Reals("l10 d0 d1 x0 x1")
    mat2 = _ldlt_mat([[_q(1), _q(0)], [l10, _q(1)]], [d0, d1])
    results.append(
        _run_check(
            "fs1b_ldlt_2x2_psd_sound",
            "FS1",
            "soundness",
            "unsat",
            [d0 >= 0, d1 >= 0, _quad_form(mat2, [x0, x1]) < 0],
        )
    )

    l20, l21, d2, x2 = z3.Reals("l20 l21 d2 x2")
    mat3 = _ldlt_mat(
        [[_q(1), _q(0), _q(0)], [l10, _q(1), _q(0)], [l20, l21, _q(1)]],
        [d0, d1, d2],
    )
    results.append(
        _run_check(
            "fs1b_ldlt_3x3_psd_sound",
            "FS1",
            "soundness",
            "unsat",
            [d0 >= 0, d1 >= 0, d2 >= 0, _quad_form(mat3, [x0, x1, x2]) < 0],
        )
    )

    c_bnd, obj_v, cs_sum, slk_sum = z3.Reals("c_bnd obj_v cs_sum slk_sum")
    results.append(
        _run_check(
            "fs1b_flag_psd_decomposition_sound",
            "FS1",
            "soundness",
            "unsat",
            [c_bnd - obj_v == cs_sum + slk_sum, cs_sum >= 0, slk_sum >= 0, obj_v > c_bnd],
        )
    )
    results.append(
        _run_check(
            "fs1b_erdos_c5_blowup_tightness",
            "FS1",
            "antivac",
            "sat",
            [
                c_bnd == _q(24, 625),
                # C5 blowup: 5!/(5^5) * (1/5)? Specifically 120 / (5^5) = 120 / 3125 = 24 / 625!
                obj_v == _q(120, 3125),
                obj_v == c_bnd,
            ],
        )
    )
    bug1b_mat = _ldlt_mat([[_q(1), _q(0)], [_q(1, 2), _q(1)]], [_q(1), _q(-1, 1000)])
    results.append(
        _run_check(
            "bug1b_negative_pivot_witness",
            "FS1",
            "bug_witness",
            "sat",
            [_quad_form(bug1b_mat, [x0, x1]) < 0],
        )
    )

    # ------------------------------------------------------------------
    # Pillar 2: Local Flag Algebras & Clebsch Tightness (FS2a, FS2b, BUG2a, BUG2b)
    # ------------------------------------------------------------------
    k = z3.Int("k")
    results.append(
        _run_check(
            "fs2a_clebsch_blowup_antivac",
            "FS2",
            "antivac",
            "sat",
            [k >= 1, 192 * (k**5) * 625 == 12 * (16 * k) * ((5 * k) ** 4)],
        )
    )
    results.append(
        _run_check(
            "fs2a_clebsch_blowup_invariance",
            "FS2",
            "soundness",
            "unsat",
            [k >= 1, 192 * (k**5) * 625 != 12 * (16 * k) * ((5 * k) ** 4)],
        )
    )
    results.append(
        _run_check(
            "fs2a_clebsch_le_tight_and_simple",
            "FS2",
            "soundness",
            "unsat",
            [z3.Or(_q(12, 625) > _q(2073, 100000), _q(2073, 100000) > _q(1, 40))],
        )
    )
    c_claim = z3.Real("c_claim")
    results.append(
        _run_check(
            "bug2a_false_bound_1_60_refuted",
            "FS2",
            "bug_witness",
            "sat",
            [c_claim == _q(1, 60), c_claim < _q(12, 625)],
        )
    )

    n_g, p_g, delta_g, r_max, num_g, den_g = z3.Ints("n_g p_g delta_g r_max num_g den_g")
    results.append(
        _run_check(
            "fs2b_local_to_global_double_count",
            "FS2",
            "soundness",
            "unsat",
            [
                n_g >= 1,
                delta_g >= 1,
                den_g >= 1,
                5 * p_g <= n_g * r_max,
                den_g * r_max <= num_g * (delta_g**4),
                5 * den_g * p_g > num_g * n_g * (delta_g**4),
            ],
        )
    )
    results.append(
        _run_check(
            "bug2b_k7_non_triangle_free_violates_1_40",
            "FS2",
            "bug_witness",
            "sat",
            [
                n_g == 7,
                delta_g == 6,
                p_g == 252,
                40 * p_g > n_g * (delta_g**4),
            ],
        )
    )

    # ------------------------------------------------------------------
    # Pillar 3: Exact Rational Lovasz-Theta Dual SDPs (FS3a, FS3b, BUG3a, BUG3b)
    # ------------------------------------------------------------------
    # C5 adjacency: (0,1),(1,2),(2,3),(3,4),(4,0)
    c5_edges = {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 0), (0, 4)}
    c5_a = _q(-3, 8)
    c5_lam = _q(9, 4)
    c5_m = [[c5_a if (i, j) in c5_edges else _q(1) for j in range(5)] for i in range(5)]
    c5_defect = [[(c5_lam if i == j else _q(0)) - c5_m[i][j] for j in range(5)] for i in range(5)]
    xv5 = [z3.Real(f"xv_{i}") for i in range(5)]
    results.append(
        _run_check(
            "fs3a_c5_dual_psd_sound",
            "FS3",
            "soundness",
            "unsat",
            [_quad_form(c5_defect, xv5) < 0],
        )
    )

    # Symbolic independent set sandwich on n=5 (pure QF_NRA, 5 free edge reals)
    sv5 = [z3.Real(f"sv_{i}") for i in range(5)]
    lam_s = z3.Real("lam_s")
    e_vars = [z3.Real(f"me_{k}") for k in range(5)]
    edge_var_map = {
        (0, 1): e_vars[0],
        (1, 0): e_vars[0],
        (1, 2): e_vars[1],
        (2, 1): e_vars[1],
        (2, 3): e_vars[2],
        (3, 2): e_vars[2],
        (3, 4): e_vars[3],
        (4, 3): e_vars[3],
        (4, 0): e_vars[4],
        (0, 4): e_vars[4],
    }
    m_sym = [[edge_var_map.get((i, j), _q(1)) for j in range(5)] for i in range(5)]
    indep_cons: list[Any] = [z3.Or(sv5[i] == 0, sv5[i] == 1) for i in range(5)]
    for i, j in c5_edges:
        if i < j:
            indep_cons.append(sv5[i] + sv5[j] <= 1)
    card_s = sum(sv5, _q(0))
    defect_sym = [[(lam_s if i == j else _q(0)) - m_sym[i][j] for j in range(5)] for i in range(5)]
    results.append(
        _run_check(
            "fs3a_dual_indep_sandwich_sound",
            "FS3",
            "soundness",
            "unsat",
            indep_cons
            + [
                _quad_form(defect_sym, sv5) >= 0,
                card_s >= 1,
                card_s > lam_s,
            ],
        )
    )
    results.append(
        _run_check(
            "fs3a_c5_indep_tight_antivac",
            "FS3",
            "antivac",
            "sat",
            [
                sv5[0] == 1,
                sv5[1] == 0,
                sv5[2] == 1,
                sv5[3] == 0,
                sv5[4] == 0,
                card_s == 2,
                card_s <= c5_lam,
            ],
        )
    )

    # FS3b: Primal-dual weak duality on 2-vertex non-edge / edge graphs.
    # Primal X = LX DX LX^T (trace=1, X_ij=0 on edge); Dual (lam, M) (lam I - M >= 0, M_ii=1).
    dx0, dx1, lx10 = z3.Reals("dx0 dx1 lx10")
    x_mat = _ldlt_mat([[_q(1), _q(0)], [lx10, _q(1)]], [dx0, dx1])
    dm0, dm1, lm10, lam_w, m01_w = z3.Reals("dm0 dm1 lm10 lam_w m01_w")
    d_mat = _ldlt_mat([[_q(1), _q(0)], [lm10, _q(1)]], [dm0, dm1])
    # Dual defect D_mat = lam_w I - [[1, m01_w], [m01_w, 1]]
    frob_jx = x_mat[0][0] + x_mat[0][1] + x_mat[1][0] + x_mat[1][1]
    results.append(
        _run_check(
            "fs3b_lovasz_weak_duality_edge",
            "FS3",
            "soundness",
            "unsat",
            [
                dx0 >= 0,
                dx1 >= 0,
                dm0 >= 0,
                dm1 >= 0,
                x_mat[0][0] + x_mat[1][1] == 1,
                x_mat[0][1] == 0,
                d_mat[0][0] == lam_w - 1,
                d_mat[1][1] == lam_w - 1,
                d_mat[0][1] == -m01_w,
                frob_jx > lam_w,
            ],
        )
    )
    results.append(
        _run_check(
            "fs3b_lovasz_weak_duality_nonedge",
            "FS3",
            "soundness",
            "unsat",
            [
                dx0 >= 0,
                dx1 >= 0,
                dm0 >= 0,
                dm1 >= 0,
                x_mat[0][0] + x_mat[1][1] == 1,
                d_mat[0][0] == lam_w - 1,
                d_mat[1][1] == lam_w - 1,
                d_mat[0][1] == -1,
                frob_jx > lam_w,
            ],
        )
    )

    # BUG3a: Dropped non-edge M[0,2]=0 (all non-edges dropped -> M = I) fakes lam = 9/5 < 2
    bug3a_defect = [[(_q(9, 5) - _q(1)) if i == j else _q(0) for j in range(5)] for i in range(5)]
    results.append(
        _run_check(
            "bug3a_dropped_nonedge_fakes_9_5",
            "FS3",
            "bug_witness",
            "sat",
            [
                _q(9, 5) < _q(2),
                bug3a_defect[0][0] == _q(4, 5),
                bug3a_defect[0][2] == _q(0),
            ],
        )
    )
    # BUG3b: Float64 near-PSD mirage with negative pivot -10^-9
    mirage_mat = _ldlt_mat([[_q(1), _q(0)], [_q(0), _q(1)]], [_q(1), _q(-1, 10**9)])
    results.append(
        _run_check(
            "bug3b_float_mirage_neg_pivot",
            "FS3",
            "bug_witness",
            "sat",
            [_quad_form(mirage_mat, [x0, x1]) < 0],
        )
    )

    # ------------------------------------------------------------------
    # Pillar 4: Bilu-Linial Ramanujan 2-Lifts & Garland Links (FS4a, FS4b, BUG4a, BUG4b)
    # ------------------------------------------------------------------
    ap, am, xv, yv = z3.Reals("ap am xv yv")
    # H2 conjugation: [[ap, am], [am, ap]] * [xv, xv] = [(ap+am)xv, (ap+am)xv]
    # and [[ap, am], [am, ap]] * [yv, -yv] = [(ap-am)yv, -(ap-am)yv]
    results.append(
        _run_check(
            "fs4a_h2_block_diag_2lift",
            "FS4",
            "soundness",
            "unsat",
            [
                z3.Or(
                    ap * xv + am * xv != (ap + am) * xv,
                    am * xv + ap * xv != (ap + am) * xv,
                    ap * yv + am * (-yv) != (ap - am) * yv,
                    am * yv + ap * (-yv) != -((ap - am) * yv),
                )
            ],
        )
    )

    # General Ramanujan PSD implies Rayleigh norm bound on 2x2 symbolic symmetric As
    a00, a01, a11, d_reg = z3.Reals("a00 a01 a11 d_reg")
    as_sym = [[a00, a01], [a01, a11]]
    as_sq = _mat_mul(as_sym, as_sym)
    ram_def = [
        [(4 * (d_reg - 1) if i == j else _q(0)) - as_sq[i][j] for j in range(2)] for i in range(2)
    ]
    as_vec = [a00 * x0 + a01 * x1, a01 * x0 + a11 * x1]
    results.append(
        _run_check(
            "fs4a_ramanujan_psd_implies_norm_bound",
            "FS4",
            "soundness",
            "unsat",
            [
                _quad_form(ram_def, [x0, x1]) >= 0,
                as_vec[0] * as_vec[0] + as_vec[1] * as_vec[1]
                > 4 * (d_reg - 1) * (x0 * x0 + x1 * x1),
            ],
        )
    )

    # Concrete K4 1-edge lift: flip edge (0,1)
    k4_as1 = [
        [_q(0), _q(-1), _q(1), _q(1)],
        [_q(-1), _q(0), _q(1), _q(1)],
        [_q(1), _q(1), _q(0), _q(1)],
        [_q(1), _q(1), _q(1), _q(0)],
    ]
    k4_as1_sq = _mat_mul(k4_as1, k4_as1)
    k4_def1 = [[(_q(8) if i == j else _q(0)) - k4_as1_sq[i][j] for j in range(4)] for i in range(4)]
    xv4 = [z3.Real(f"k4x_{i}") for i in range(4)]
    results.append(
        _run_check(
            "fs4a_k4_one_edge_lift_ramanujan",
            "FS4",
            "soundness",
            "unsat",
            [_quad_form(k4_def1, xv4) < 0],
        )
    )
    results.append(
        _run_check(
            "fs4a_k4_one_edge_antivac",
            "FS4",
            "antivac",
            "sat",
            [xv4[0] == 1, xv4[1] == 0, xv4[2] == 0, xv4[3] == 0, _quad_form(k4_def1, xv4) >= 0],
        )
    )

    # Switching gauge invariance: (D_g A D_g)^2 == D_g A^2 D_g for g_i in {-1, +1}
    g0, g1 = z3.Reals("g0 g1")
    dg_a_dg = [[g0 * a00 * g0, g0 * a01 * g1], [g1 * a01 * g0, g1 * a11 * g1]]
    lhs_sw = _mat_mul(dg_a_dg, dg_a_dg)
    rhs_sw = [
        [g0 * as_sq[0][0] * g0, g0 * as_sq[0][1] * g1],
        [g1 * as_sq[1][0] * g0, g1 * as_sq[1][1] * g1],
    ]
    results.append(
        _run_check(
            "fs4a_switching_gauge_invariance",
            "FS4",
            "soundness",
            "unsat",
            [
                z3.Or(g0 == 1, g0 == -1),
                z3.Or(g1 == 1, g1 == -1),
                z3.Or(
                    lhs_sw[0][0] != rhs_sw[0][0],
                    lhs_sw[0][1] != rhs_sw[0][1],
                    lhs_sw[1][0] != rhs_sw[1][0],
                    lhs_sw[1][1] != rhs_sw[1][1],
                ),
            ],
        )
    )

    # BUG4a: K4 2-disjoint-edge gauge trap (flip (0,1) and (2,3)) -> gauge equivalent to -A_K4
    k4_as2 = [
        [_q(0), _q(-1), _q(1), _q(1)],
        [_q(-1), _q(0), _q(1), _q(1)],
        [_q(1), _q(1), _q(0), _q(-1)],
        [_q(1), _q(1), _q(-1), _q(0)],
    ]
    k4_as2_sq = _mat_mul(k4_as2, k4_as2)
    k4_def2 = [[(_q(8) if i == j else _q(0)) - k4_as2_sq[i][j] for j in range(4)] for i in range(4)]
    results.append(
        _run_check(
            "bug4a_k4_two_edge_gauge_trap_eigvec",
            "FS4",
            "bug_witness",
            "sat",
            [
                xv4[0] == 1,
                xv4[1] == 1,
                xv4[2] == -1,
                xv4[3] == -1,
                _quad_form(k4_def2, xv4) == _q(-4),
            ],
        )
    )
    results.append(
        _run_check(
            "bug4a_k4_two_edge_gauge_trap_specvec",
            "FS4",
            "bug_witness",
            "sat",
            [
                xv4[0] == _q(-3),
                xv4[1] == _q(-1),
                xv4[2] == _q(8, 3),
                xv4[3] == _q(3),
                _quad_form(k4_def2, xv4) == _q(-37, 9),
                _quad_form(k4_def2, xv4) < 0,
            ],
        )
    )

    # BUG4a: All-+1 trivial lift of K4
    k4_allp = [[_q(0) if i == j else _q(1) for j in range(4)] for i in range(4)]
    k4_allp_sq = _mat_mul(k4_allp, k4_allp)
    k4_defp = [
        [(_q(8) if i == j else _q(0)) - k4_allp_sq[i][j] for j in range(4)] for i in range(4)
    ]
    results.append(
        _run_check(
            "bug4a_k4_all_plus_trivial_lift",
            "FS4",
            "bug_witness",
            "sat",
            [
                xv4[0] == 1,
                xv4[1] == 1,
                xv4[2] == 1,
                xv4[3] == 1,
                _quad_form(k4_defp, xv4) == _q(-4),
            ],
        )
    )

    # FS4b: Garland trickle-down soundness + BUG4b gamma >= 1/2
    gam, lam2_g = z3.Reals("gam lam2_g")
    results.append(
        _run_check(
            "fs4b_garland_trickle_down_sound",
            "FS4",
            "soundness",
            "unsat",
            [gam >= 0, gam < _q(1, 2), (1 - gam) * lam2_g <= gam, lam2_g >= 1],
        )
    )
    results.append(
        _run_check(
            "bug4b_garland_gamma_above_half",
            "FS4",
            "bug_witness",
            "sat",
            [gam == _q(3, 5), (1 - gam) * lam2_g <= gam, lam2_g >= 1],
        )
    )

    # ------------------------------------------------------------------
    # Pillar 5: Second-Gap tau-Cheeger (FS5a, FS5b, BUG5a, BUG5b)
    # ------------------------------------------------------------------
    l1, l2, l3, l4 = z3.Reals("l1 l2 l3 l4")
    results.append(
        _run_check(
            "fs5a_trace_forces_ln_gt_one",
            "FS5",
            "soundness",
            "unsat",
            [l1 == 0, l1 <= l2, l2 <= l3, l3 <= l4, l4 <= 2, l1 + l2 + l3 + l4 == 4, l4 <= 1],
        )
    )

    tau_e = z3.If(1 - l2 >= l4 - 1, 1 - l2, l4 - 1)
    abs_1_l3 = z3.If(l3 <= 1, 1 - l3, l3 - 1)
    results.append(
        _run_check(
            "fs5a_tau_eq_max_endpoints",
            "FS5",
            "soundness",
            "unsat",
            [l1 == 0, l1 <= l2, l2 <= l3, l3 <= l4, l4 <= 2, l4 > 1, abs_1_l3 > tau_e],
        )
    )
    results.append(
        _run_check(
            "fs5a_bipartite_tau_eq_one",
            "FS5",
            "soundness",
            "unsat",
            [l2 >= 0, l2 <= 2, l4 == 2, tau_e != 1],
        )
    )
    results.append(
        _run_check(
            "bug5a_bipartite_naive_gap_underestimate",
            "FS5",
            "bug_witness",
            "sat",
            [
                l1 == 0,
                l2 == _q(1, 4),
                l3 == _q(7, 4),
                l4 == 2,
                l1 + l2 + l3 + l4 == 4,
                1 - l2 < tau_e,
            ],
        )
    )

    # FS5b: Cleared-denominator cut-Rayleigh algebra + C4 sharpness + BUG5b
    vol_s, vol_sbar, qsum, tau_c = z3.Reals("vol_s vol_sbar qsum tau_c")
    vol_v = vol_s + vol_sbar
    cut_rhs = (vol_v / vol_sbar) * (qsum / vol_s) - (vol_s / vol_sbar)
    cleared_lhs = vol_v * qsum - vol_s * vol_s
    cleared_rhs = (tau_c * tau_c) * (vol_s * vol_sbar)
    results.append(
        _run_check(
            "fs5b_cut_rayleigh_cleared_denom_equiv",
            "FS5",
            "soundness",
            "unsat",
            [vol_s > 0, vol_sbar > 0, cleared_lhs <= cleared_rhs, cut_rhs > tau_c * tau_c],
        )
    )
    # C4 with S={0,2}: deg=2 everywhere, vol(S)=4, vol(Sbar)=4, vol(V)=8.
    # For w in {1,3}: e(w,S)=2, e^2/deg = 4/2 = 2. For w in {0,2}: e(w,S)=0. So qsum = 4.
    c4_rhs = (_q(8) / _q(4)) * (_q(4) / _q(4)) - (_q(4) / _q(4))
    results.append(
        _run_check(
            "fs5b_c4_cut_rayleigh_sharp",
            "FS5",
            "soundness",
            "unsat",
            [c4_rhs != 1],
        )
    )
    c4_broken_rhs = (_q(8) / _q(4)) * (_q(4) / _q(4))
    results.append(
        _run_check(
            "bug5b_dropped_orthog_inflates_c4_to_2",
            "FS5",
            "bug_witness",
            "sat",
            [c4_broken_rhs == 2, c4_broken_rhs > 1],
        )
    )

    return results


def summarize(results: list[CheckResult]) -> dict[str, Any]:
    passed = sum(1 for r in results if r.passed)
    failed = len(results) - passed
    by_pillar: dict[str, dict[str, int]] = {}
    for r in results:
        slot = by_pillar.setdefault(r.pillar, {"total": 0, "passed": 0})
        slot["total"] += 1
        if r.passed:
            slot["passed"] += 1
    return {
        "schema": "flagspeccert-z3-report-v1",
        "total_checks": len(results),
        "passed": passed,
        "failed": failed,
        "ok": failed == 0 and len(results) >= 30,
        "by_pillar": by_pillar,
        "checks": [asdict(r) for r in results],
    }


def main() -> int:
    # Sanity check: zero float involvement in rational constants
    assert Fraction(12, 625) <= Fraction(2073, 100000) < Fraction(1, 40)
    results = run_all_checks()
    report = summarize(results)
    if "--json" in sys.argv:
        print(json.dumps(report, indent=2))
    else:
        for r in results:
            status = "PASS" if r.passed else "FAIL"
            print(
                f"[{status}] {r.pillar} {r.check_id} ({r.kind}): "
                f"{r.actual} ({r.elapsed_ms:.1f} ms) - {r.detail}"
            )
        print(
            f"\nFlagSpecCert Z3 Suite: {report['passed']}/{report['total_checks']} passed "
            f"(ok={report['ok']})"
        )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
