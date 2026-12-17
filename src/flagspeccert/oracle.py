"""Live small-step operational oracle across all 46 canonical golden vectors.

Evaluates every specification in ``artifacts/golden_vectors.json`` (GV01..GV46)
directly from operational combinatorics, exact rational matrix algebra, and
fail-closed verifiers — closing the Hansen et al. (arXiv:2610.08144) semantic
fidelity loop (Lean EmitGoldenVectors <-> Python/Z3 <-> Live Operational Oracle).
"""

from __future__ import annotations

from fractions import Fraction

from .cheeger_tau import (
    broken_cut_rayleigh_rhs,
    exact_cut_rayleigh_rhs,
    tau_max_exact,
    verify_cheeger_cut_bound,
    verify_tau_report,
)
from .flag_algebra import (
    mantel_cs_unlabel,
    verify_c5_blowup_tightness,
    verify_erdos_pentagon,
    verify_k4_free_turan,
    verify_mantel_certificate,
)
from .ir import GoldenVector, GraphSpec
from .local_flag import (
    CLEBSCH_RATIO_EXACT,
    LOCAL_FLAG_SIMPLE_BOUND,
    LOCAL_FLAG_TIGHT_BOUND,
    build_clebsch_graph,
    count_unlabeled_c5,
    find_triangle_witness,
    verify_clebsch_blowup,
    verify_clebsch_combinatorics,
    verify_local_flag_pentagon_bound,
)
from .lovasz_theta import (
    build_c5_canonical_dual,
    complete_graph,
    cycle_graph,
    has_independent_set_of_size,
    verify_lovasz_dual_exact,
)
from .ramanujan_lift import (
    build_octahedron_complex,
    ramanujan_defect_matrix,
    verify_garland_link_complex,
    verify_ramanujan_lift_exact,
)
from .rat_ldlt import exact_ldlt_factor, quad_form_exact, verify_ldlt_exact


def _gv(
    vid: str,
    pillar: str,
    verdict: bool,
    val: Fraction,
    int_witness: int,
    tag: str,
) -> GoldenVector:
    return GoldenVector(
        id=vid,
        pillar=pillar,
        verdict=verdict,
        exact_num=int(val.numerator),
        exact_den=int(val.denominator),
        int_witness=int_witness,
        tag=tag,
    )


def evaluate_all_golden_vectors_live() -> list[GoldenVector]:
    """Compute all 46 canonical FlagSpecCert golden vectors live from first principles."""
    out: list[GoldenVector] = []

    # ------------------------------------------------------------------
    # Pillar 1: FS1a / FS1b / BUG1a / BUG1b (GV01..GV10)
    # ------------------------------------------------------------------
    v01 = verify_mantel_certificate(Fraction(1, 4), Fraction(0), Fraction(3, 4))
    assert v01.exact_value is not None
    out.append(
        _gv(
            "GV01_FS1a_mantel_turan_balanced",
            "FS1a",
            v01.ok,
            v01.exact_value,
            1,
            "mantel_turan_half",
        )
    )

    v02 = verify_mantel_certificate(Fraction(1), Fraction(0), Fraction(0))
    assert v02.exact_value is not None
    out.append(
        _gv("GV02_FS1a_mantel_empty_graph", "FS1a", v02.ok, v02.exact_value, 0, "mantel_empty_zero")
    )

    v03 = verify_mantel_certificate(Fraction(1, 2), Fraction(1, 2), Fraction(0))
    assert v03.exact_value is not None
    out.append(
        _gv(
            "GV03_FS1a_mantel_star_interior",
            "FS1a",
            v03.ok,
            v03.exact_value,
            1,
            "mantel_interior_sixth",
        )
    )

    cs_turan = mantel_cs_unlabel(Fraction(1, 4), Fraction(0), Fraction(3, 4))
    out.append(
        _gv(
            "GV04_FS1a_mantel_cs_residual_turan",
            "FS1a",
            cs_turan >= 0,
            cs_turan,
            0,
            "mantel_cs_tight_zero",
        )
    )

    v05 = verify_k4_free_turan()
    assert v05.exact_value is not None
    out.append(
        _gv(
            "GV05_FS1b_k4_free_turan_bound",
            "FS1b",
            v05.ok,
            v05.exact_value,
            v05.int_witness,
            "k4_free_turan_two_thirds",
        )
    )

    v06 = verify_erdos_pentagon()
    assert v06.exact_value is not None
    out.append(
        _gv(
            "GV06_FS1b_erdos_pentagon_cert",
            "FS1b",
            v06.ok,
            v06.exact_value,
            v06.int_witness,
            "erdos_pentagon_24_625",
        )
    )

    v07 = verify_c5_blowup_tightness()
    assert v07.exact_value is not None
    out.append(
        _gv(
            "GV07_FS1b_erdos_c5_blowup_tight",
            "FS1b",
            v07.ok,
            v07.exact_value,
            v07.int_witness,
            "c5_blowup_achieves_24_625",
        )
    )

    v08 = verify_mantel_certificate(Fraction(0), Fraction(0), Fraction(6, 5))
    assert v08.exact_value is not None
    out.append(
        _gv(
            "GV08_BUG1a_broken_norm",
            "BUG1a",
            v08.ok,
            v08.exact_value,
            0,
            "flag_chain_rule_or_psd_missing",
        )
    )

    v09 = verify_mantel_certificate(Fraction(1, 8), Fraction(0), Fraction(7, 8))
    assert v09.exact_value is not None
    out.append(
        _gv(
            "GV09_BUG1a_dropped_cs_psd",
            "BUG1a",
            v09.ok,
            v09.exact_value,
            0,
            "flag_cs_psd_violated_7_12",
        )
    )

    bug1b_m = [[Fraction(1), Fraction(1, 2)], [Fraction(1, 2), Fraction(249, 1000)]]
    bug1b_l = [[Fraction(1), Fraction(0)], [Fraction(1, 2), Fraction(1)]]
    bug1b_d = [Fraction(1), Fraction(-1, 1000)]
    r10 = verify_ldlt_exact(bug1b_m, bug1b_l, bug1b_d)
    assert r10.failing_pivot is not None
    out.append(
        _gv(
            "GV10_BUG1b_neg_pivot_gram",
            "BUG1b",
            r10.ok,
            r10.failing_pivot,
            0,
            "ldlt_negative_pivot",
        )
    )

    # ------------------------------------------------------------------
    # Pillar 2: FS2a / FS2b / BUG2a / BUG2b (GV11..GV21)
    # ------------------------------------------------------------------
    cl = build_clebsch_graph()
    cl_tf = find_triangle_witness(cl) is None
    out.append(
        _gv(
            "GV11_FS2a_clebsch_triangle_free",
            "FS2a",
            cl_tf,
            Fraction(cl.n),
            cl.n,
            "clebsch_k3_free",
        )
    )

    reg_cl = cl.regular_degree()
    assert reg_cl is not None
    out.append(
        _gv(
            "GV12_FS2a_clebsch_five_regular",
            "FS2a",
            reg_cl == 5,
            Fraction(reg_cl),
            2 * cl.num_edges,
            "clebsch_5_regular_40_edges",
        )
    )

    v13 = verify_clebsch_combinatorics()
    assert v13.exact_value is not None
    out.append(
        _gv(
            "GV13_FS2a_clebsch_pentagon_count",
            "FS2a",
            v13.ok,
            v13.exact_value,
            v13.int_witness,
            "clebsch_192_pentagons",
        )
    )

    v14 = verify_clebsch_blowup(2)
    assert v14.exact_value is not None
    out.append(
        _gv(
            "GV14_FS2a_clebsch_blowup_k2",
            "FS2a",
            v14.ok,
            v14.exact_value,
            v14.int_witness,
            "clebsch_blowup_k2_invariant",
        )
    )

    v15 = verify_clebsch_blowup(3)
    assert v15.exact_value is not None
    out.append(
        _gv(
            "GV15_FS2a_clebsch_blowup_k3",
            "FS2a",
            v15.ok,
            v15.exact_value,
            v15.int_witness,
            "clebsch_blowup_k3_invariant",
        )
    )

    v16 = verify_clebsch_blowup(4)
    assert v16.exact_value is not None
    out.append(
        _gv(
            "GV16_FS2a_clebsch_blowup_k4",
            "FS2a",
            v16.ok,
            v16.exact_value,
            v16.int_witness,
            "clebsch_blowup_k4_invariant",
        )
    )

    ok_17 = CLEBSCH_RATIO_EXACT <= LOCAL_FLAG_SIMPLE_BOUND
    out.append(
        _gv(
            "GV17_FS2b_local_flag_simple_40",
            "FS2b",
            ok_17,
            LOCAL_FLAG_SIMPLE_BOUND,
            40,
            "local_flag_bound_1_40",
        )
    )

    ok_18 = CLEBSCH_RATIO_EXACT <= LOCAL_FLAG_TIGHT_BOUND
    out.append(
        _gv(
            "GV18_FS2b_local_flag_tight_2073",
            "FS2b",
            ok_18,
            LOCAL_FLAG_TIGHT_BOUND,
            2073,
            "local_flag_bound_2073_100000",
        )
    )

    v19 = verify_local_flag_pentagon_bound(cl, claimed_ceiling=Fraction(1, 60))
    assert v19.exact_value is not None
    out.append(
        _gv(
            "GV19_BUG2a_false_ceiling_1_60",
            "BUG2a",
            v19.ok,
            v19.exact_value,
            v19.int_witness,
            "clebsch_counterexample_refuted",
        )
    )

    k5 = complete_graph(5)
    v20 = verify_local_flag_pentagon_bound(k5, claimed_ceiling=LOCAL_FLAG_SIMPLE_BOUND)
    assert v20.exact_value is not None
    out.append(
        _gv(
            "GV20_BUG2b_k5_triangle_witness",
            "BUG2b",
            v20.ok,
            v20.exact_value,
            v20.int_witness,
            "triangle_witness_detected_k5",
        )
    )

    k7 = complete_graph(7)
    p_k7 = count_unlabeled_c5(k7)
    v21 = verify_local_flag_pentagon_bound(k7, claimed_ceiling=LOCAL_FLAG_SIMPLE_BOUND)
    assert v21.exact_value is not None
    out.append(
        _gv(
            "GV21_BUG2b_k7_exceeds_1_40",
            "BUG2b",
            v21.ok,
            v21.exact_value,
            p_k7,
            "triangle_witness_k7_exceeds_1_40",
        )
    )

    # ------------------------------------------------------------------
    # Pillar 3: FS3a / FS3b / BUG3a / BUG3b (GV22..GV30)
    # ------------------------------------------------------------------
    c5, c5_lam, c5_m = build_c5_canonical_dual()
    v22 = verify_lovasz_dual_exact(c5, c5_lam, c5_m)
    assert v22.exact_value is not None
    out.append(
        _gv(
            "GV22_FS3a_c5_lovasz_dual_cert",
            "FS3a",
            v22.ok,
            v22.exact_value,
            v22.int_witness,
            "c5_lovasz_dual_9_4",
        )
    )

    ok_23 = has_independent_set_of_size(c5, [0, 2])
    out.append(
        _gv("GV23_FS3a_c5_indep_witness", "FS3a", ok_23, Fraction(2), 2, "c5_indep_witness_size_2")
    )

    out.append(
        _gv(
            "GV24_FS3a_c5_dual_offdiag_param",
            "FS3a",
            c5_m[0][1] == Fraction(-3, 8),
            c5_m[0][1],
            5,
            "c5_dual_edge_entry_neg_3_8",
        )
    )

    c5_def = [
        [(c5_lam if i == j else Fraction(0)) - c5_m[i][j] for j in range(5)] for i in range(5)
    ]
    c5_ldlt = exact_ldlt_factor(c5_def)
    assert c5_ldlt.ok and c5_ldlt.diag is not None
    out.append(
        _gv(
            "GV25_FS3a_c5_dual_last_pivot",
            "FS3a",
            c5_ldlt.diag[4] >= 0,
            c5_ldlt.diag[4],
            4,
            "c5_dual_last_pivot_nonneg",
        )
    )

    k4 = complete_graph(4)
    k4_m = [[Fraction(1) if i == j else Fraction(0) for j in range(4)] for i in range(4)]
    v26 = verify_lovasz_dual_exact(k4, Fraction(1), k4_m)
    assert v26.exact_value is not None
    out.append(
        _gv(
            "GV26_FS3b_k4_lovasz_dual_exact",
            "FS3b",
            v26.ok,
            v26.exact_value,
            v26.int_witness,
            "k4_lovasz_dual_exact_1",
        )
    )

    m_drop1 = [row[:] for row in c5_m]
    m_drop1[0][2] = Fraction(0)
    m_drop1[2][0] = Fraction(0)
    v27 = verify_lovasz_dual_exact(c5, c5_lam, m_drop1)
    assert v27.exact_value is not None
    out.append(
        _gv(
            "GV27_BUG3a_c5_dropped_single_nonedge",
            "BUG3a",
            v27.ok,
            v27.exact_value,
            v27.int_witness,
            "lovasz_nonedge_constraint_breach",
        )
    )

    m_drop_all = [[Fraction(1) if i == j else Fraction(0) for j in range(5)] for i in range(5)]
    v28 = verify_lovasz_dual_exact(c5, Fraction(9, 5), m_drop_all)
    out.append(
        _gv(
            "GV28_BUG3a_c5_dropped_all_nonedges_9_5",
            "BUG3a",
            v28.ok,
            Fraction(9, 5),
            2,
            "lovasz_fake_bound_9_5",
        )
    )

    mirage_m = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1, 10**9)]]
    r29 = exact_ldlt_factor(mirage_m)
    assert r29.failing_pivot is not None
    out.append(
        _gv(
            "GV29_BUG3b_neg_pivot_mirage_1e9",
            "BUG3b",
            r29.ok,
            r29.failing_pivot,
            0,
            "exact_rational_ldlt_mirage_fail",
        )
    )

    m_asym = [row[:] for row in c5_m]
    m_asym[1][0] = Fraction(0)
    v30 = verify_lovasz_dual_exact(c5, c5_lam, m_asym)
    assert v30.exact_value is not None
    out.append(
        _gv(
            "GV30_BUG3b_asymmetric_dual_matrix",
            "BUG3b",
            v30.ok,
            v30.exact_value,
            0,
            "lovasz_asymmetry_fail",
        )
    )

    # ------------------------------------------------------------------
    # Pillar 4: FS4a / FS4b / BUG4a / BUG4b (GV31..GV39)
    # ------------------------------------------------------------------
    v31 = verify_ramanujan_lift_exact(k4, {(0, 1)}, degree=3)
    assert v31.exact_value is not None
    out.append(
        _gv(
            "GV31_FS4a_k4_1edge_ramanujan",
            "FS4a",
            v31.ok,
            v31.exact_value,
            v31.int_witness,
            "k4_1edge_ramanujan_certified",
        )
    )

    k4_def1 = ramanujan_defect_matrix(k4, {(0, 1)}, degree=3)
    k4_ldlt1 = exact_ldlt_factor(k4_def1)
    assert k4_ldlt1.ok and k4_ldlt1.diag is not None
    out.append(
        _gv(
            "GV32_FS4a_k4_1edge_pivot1",
            "FS4a",
            k4_ldlt1.diag[1] >= 0,
            k4_ldlt1.diag[1],
            4,
            "k4_1edge_pivot1_21_5",
        )
    )

    k4_def2 = ramanujan_defect_matrix(k4, {(0, 1), (2, 3)}, degree=3)
    q33 = quad_form_exact(k4_def2, [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)])
    out.append(
        _gv(
            "GV33_FS4a_k4_2edge_trap_eigvec",
            "FS4a",
            q33 >= 0,
            q33,
            int(q33.numerator),
            "ramanujan_gauge_trap_eigvec",
        )
    )

    q34 = quad_form_exact(k4_def2, [Fraction(-3), Fraction(-1), Fraction(8, 3), Fraction(3)])
    out.append(
        _gv(
            "GV34_FS4a_k4_2edge_trap_specvec",
            "FS4a",
            q34 >= 0,
            q34,
            int(q34.numerator),
            "ramanujan_gauge_trap_neg_37_9",
        )
    )

    octa_n, octa_e, octa_t, octa_c = build_octahedron_complex()
    v35 = verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(0))
    assert v35.exact_value is not None
    out.append(
        _gv(
            "GV35_FS4b_octahedron_colorable_2d",
            "FS4b",
            v35.ok,
            v35.exact_value,
            octa_n,
            "octahedron_3colorable_garland_0",
        )
    )

    v36 = verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(1, 3))
    gap36 = Fraction(1) - Fraction(2) * Fraction(1, 3)
    out.append(
        _gv("GV36_FS4b_garland_gamma_1_3", "FS4b", v36.ok, gap36, 1, "garland_gamma_1_3_gap_1_3")
    )

    v37 = verify_ramanujan_lift_exact(k4, set(), degree=3)
    assert v37.exact_value is not None
    out.append(
        _gv(
            "GV37_BUG4a_k4_all_plus_trivial",
            "BUG4a",
            v37.ok,
            v37.exact_value,
            v37.int_witness,
            "ramanujan_trivial_lift_disconnected",
        )
    )

    v38 = verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(1, 2))
    out.append(
        _gv(
            "GV38_BUG4b_garland_gamma_half",
            "BUG4b",
            v38.ok,
            Fraction(1, 2),
            0,
            "garland_threshold_collapse_half",
        )
    )

    v39 = verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(3, 5))
    assert v39.exact_value is not None
    out.append(
        _gv(
            "GV39_BUG4b_garland_gamma_3_5",
            "BUG4b",
            v39.ok,
            v39.exact_value,
            0,
            "garland_colorability_or_gamma_breach",
        )
    )

    # ------------------------------------------------------------------
    # Pillar 5: FS5a / FS5b / BUG5a / BUG5b / PIPELINE (GV40..GV46)
    # ------------------------------------------------------------------
    c4 = cycle_graph(4)
    v40 = verify_tau_report(c4, Fraction(1), lam2=Fraction(1, 4), lam_n=Fraction(2))
    assert v40.exact_value is not None
    out.append(
        _gv(
            "GV40_FS5a_bipartite_tau_eq_one",
            "FS5a",
            v40.ok,
            v40.exact_value,
            1,
            "bipartite_tau_eq_one",
        )
    )

    tau41 = tau_max_exact(Fraction(1, 2), Fraction(3, 2))
    out.append(
        _gv(
            "GV41_FS5a_nonbipartite_strict_gap",
            "FS5a",
            tau41 < Fraction(1),
            tau41,
            1,
            "nonbipartite_tau_half",
        )
    )

    rhs42, meta42 = exact_cut_rayleigh_rhs(c4, {0, 2})
    v42 = verify_cheeger_cut_bound(c4, {0, 2}, Fraction(1))
    out.append(
        _gv(
            "GV42_FS5b_c4_cut_rayleigh_sharp",
            "FS5b",
            v42.ok and rhs42 == Fraction(1),
            rhs42,
            int(meta42["vol_s"]),
            "c4_cut_rayleigh_sharp_one",
        )
    )

    v43 = verify_tau_report(c4, Fraction(3, 4), lam2=Fraction(1, 4), lam_n=Fraction(2))
    assert v43.exact_value is not None
    out.append(
        _gv(
            "GV43_BUG5a_bipartite_naive_gap",
            "BUG5a",
            v43.ok,
            v43.exact_value,
            0,
            "bipartite_tau_underestimate",
        )
    )

    broken44 = broken_cut_rayleigh_rhs(c4, {0, 2})
    v44 = verify_cheeger_cut_bound(c4, {0, 2}, Fraction(1), claimed_rhs=broken44)
    out.append(
        _gv(
            "GV44_BUG5b_c4_dropped_orthog",
            "BUG5b",
            v44.ok,
            broken44,
            2,
            "cheeger_cut_formula_mismatch",
        )
    )

    v45 = verify_cheeger_cut_bound(c4, set(), Fraction(1))
    assert v45.exact_value is not None
    out.append(
        _gv(
            "GV45_BUG5b_empty_cut_rejected",
            "BUG5b",
            v45.ok,
            v45.exact_value,
            0,
            "cheeger_empty_cut_rejected",
        )
    )

    # GV46: Compositional 5-pillar pipeline check
    pipe_ok = v06.ok and v13.ok and v22.ok and v31.ok and v35.ok and v42.ok
    out.append(
        _gv(
            "GV46_PIPELINE_all_five_pillars",
            "PIPELINE",
            pipe_ok,
            Fraction(24, 625),
            5,
            "flagspec_pipeline_all_five_pass",
        )
    )

    assert len(out) == 46
    return out


def verify_graph_oracle_summary(graph: GraphSpec) -> dict[str, object]:
    """Quick live operational summary for arbitrary finite graphs."""
    tri = find_triangle_witness(graph)
    return {
        "name": graph.name,
        "n": graph.n,
        "edges": graph.num_edges,
        "max_degree": graph.max_degree(),
        "regular_degree": graph.regular_degree(),
        "triangle_free": tri is None,
        "triangle_witness": list(tri) if tri is not None else None,
    }
