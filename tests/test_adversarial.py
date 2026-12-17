"""Adversarial Red-Team Suite: 12/12 Attacks (ATK-01..ATK-12) Blocked Fail-Closed (0 FN / 0 FP)."""

from __future__ import annotations

import tempfile
from fractions import Fraction
from pathlib import Path

from flagspeccert.cheeger_tau import (
    broken_cut_rayleigh_rhs,
    verify_cheeger_cut_bound,
    verify_tau_report,
)
from flagspeccert.flag_algebra import verify_erdos_pentagon, verify_mantel_certificate
from flagspeccert.local_flag import (
    LOCAL_FLAG_SIMPLE_BOUND,
    build_clebsch_graph,
    verify_clebsch_combinatorics,
    verify_local_flag_pentagon_bound,
)
from flagspeccert.lovasz_theta import (
    build_c5_canonical_dual,
    complete_graph,
    cycle_graph,
    verify_lovasz_dual_exact,
)
from flagspeccert.ramanujan_lift import (
    build_octahedron_complex,
    is_gauge_equivalent_to_neg_base,
    verify_garland_link_complex,
    verify_ramanujan_lift_exact,
)
from flagspeccert.rat_ldlt import exact_ldlt_factor, verify_ldlt_exact
from flagspeccert.verify import verify_golden_vectors_artifact

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_atk01_bug1a_mantel_missing_norm_or_cs_psd() -> None:
    v_cs = verify_mantel_certificate(Fraction(1, 8), Fraction(0), Fraction(7, 8))
    assert not v_cs.ok
    assert v_cs.pillar == "BUG1a"
    v_norm = verify_mantel_certificate(Fraction(0), Fraction(0), Fraction(6, 5))
    assert not v_norm.ok
    assert v_norm.reason == "flag_chain_rule_or_psd_missing"


def test_atk02_bug1b_negative_pivot_gram_rejected() -> None:
    m = [[Fraction(1), Fraction(1, 2)], [Fraction(1, 2), Fraction(249, 1000)]]
    lower = [[Fraction(1), Fraction(0)], [Fraction(1, 2), Fraction(1)]]
    diag = [Fraction(1), Fraction(-1, 1000)]
    r = verify_ldlt_exact(m, lower, diag)
    assert not r.ok
    assert r.reason == "ldlt_negative_pivot"
    assert r.failing_index == 1
    assert r.counterexample_quad is not None and r.counterexample_quad < 0


def test_atk03_bug2a_forged_pentagon_ceiling_1_60_rejected() -> None:
    v = verify_local_flag_pentagon_bound(build_clebsch_graph(), claimed_ceiling=Fraction(1, 60))
    assert not v.ok
    assert v.reason == "clebsch_counterexample_refuted"


def test_atk04_bug2b_non_triangle_free_k5_rejected_with_witness() -> None:
    v = verify_local_flag_pentagon_bound(complete_graph(5), claimed_ceiling=LOCAL_FLAG_SIMPLE_BOUND)
    assert not v.ok
    assert v.reason == "triangle_witness_detected"
    assert v.details["triangle"] == [0, 1, 2]


def test_atk05_bug3a_c5_dropped_nonedge_rejected() -> None:
    c5, lam, m = build_c5_canonical_dual()
    bad_m = [row[:] for row in m]
    bad_m[0][2] = Fraction(0)
    bad_m[2][0] = Fraction(0)
    v = verify_lovasz_dual_exact(c5, lam, bad_m)
    assert not v.ok
    assert v.reason == "lovasz_nonedge_constraint_breach"
    assert v.details["breach_index"] == [0, 2]


def test_atk06_bug3b_float_mirage_1e9_and_asymmetry_rejected() -> None:
    mirage = exact_ldlt_factor([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1, 10**9)]])
    assert not mirage.ok
    assert mirage.failing_pivot == Fraction(-1, 10**9)

    c5, lam, m = build_c5_canonical_dual()
    asym_m = [row[:] for row in m]
    asym_m[1][0] = Fraction(0)
    v = verify_lovasz_dual_exact(c5, lam, asym_m)
    assert not v.ok
    assert v.reason == "lovasz_asymmetry_fail"


def test_atk07_bug4a_k4_two_edge_gauge_trap_rejected() -> None:
    k4 = complete_graph(4)
    assert is_gauge_equivalent_to_neg_base(k4, {(0, 1), (2, 3)})
    v = verify_ramanujan_lift_exact(k4, {(0, 1), (2, 3)}, degree=3)
    assert not v.ok
    assert v.reason == "ramanujan_gauge_trivial_or_psd_fail"


def test_atk08_bug4a_k4_all_plus_trivial_lift_rejected() -> None:
    k4 = complete_graph(4)
    v = verify_ramanujan_lift_exact(k4, set(), degree=3)
    assert not v.ok
    assert v.reason == "ramanujan_trivial_lift_disconnected"


def test_atk09_bug4b_garland_gamma_and_colorability_rejected() -> None:
    octa_n, octa_e, octa_t, octa_c = build_octahedron_complex()
    v_gam = verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(3, 5))
    assert not v_gam.ok
    assert v_gam.reason == "garland_colorability_or_gamma_breach"

    bad_colors = [0, 0, 0, 1, 2, 2]
    v_col = verify_garland_link_complex(octa_n, octa_e, octa_t, bad_colors, Fraction(0))
    assert not v_col.ok
    assert v_col.reason == "garland_colorability_or_gamma_breach"


def test_atk10_bug5a_bipartite_naive_gap_rejected() -> None:
    c4 = cycle_graph(4)
    v = verify_tau_report(c4, Fraction(3, 4), lam2=Fraction(1, 4), lam_n=Fraction(2))
    assert not v.ok
    assert v.reason == "bipartite_tau_underestimate"


def test_atk11_bug5b_dropped_orthog_and_empty_cut_rejected() -> None:
    c4 = cycle_graph(4)
    broken = broken_cut_rayleigh_rhs(c4, {0, 2})
    assert broken == Fraction(2)
    v = verify_cheeger_cut_bound(c4, {0, 2}, Fraction(1), claimed_rhs=broken)
    assert not v.ok
    assert v.reason == "cheeger_cut_formula_mismatch"

    v_empty = verify_cheeger_cut_bound(c4, set(), Fraction(1))
    assert not v_empty.ok
    assert v_empty.reason == "cheeger_empty_cut_rejected"


def test_atk12_tampered_sha256_and_denom_cap_dos_rejected() -> None:
    orig_json = REPO_ROOT / "artifacts" / "golden_vectors.json"
    orig_sha = REPO_ROOT / "artifacts" / "golden_vectors.json.sha256"
    with tempfile.TemporaryDirectory() as td:
        tampered = Path(td) / "golden_vectors.json"
        raw = bytearray(orig_json.read_bytes())
        raw[10] ^= 0x01
        tampered.write_bytes(bytes(raw))
        v_sha = verify_golden_vectors_artifact(tampered, orig_sha)
        assert not v_sha.ok
        assert v_sha.reason == "sha256_or_denom_cap_breach"

    dos_res = exact_ldlt_factor([[Fraction(1, 1 << 300)]], max_den_bits=256)
    assert not dos_res.ok
    assert "denom_bits_exceeded" in dos_res.reason


def test_zero_false_positives_on_valid_certificates() -> None:
    """Confirm 0 false positives on valid witnesses across all 5 pillars."""
    c5, lam, m = build_c5_canonical_dual()
    k4 = complete_graph(4)
    octa_n, octa_e, octa_t, octa_c = build_octahedron_complex()
    assert verify_mantel_certificate(Fraction(1, 4), Fraction(0), Fraction(3, 4)).ok
    assert verify_erdos_pentagon().ok
    assert verify_clebsch_combinatorics().ok
    assert verify_lovasz_dual_exact(c5, lam, m).ok
    assert verify_ramanujan_lift_exact(k4, {(0, 1)}, degree=3).ok
    assert verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(0)).ok
    assert verify_cheeger_cut_bound(cycle_graph(4), {0, 2}, Fraction(1)).ok
    assert verify_golden_vectors_artifact(
        REPO_ROOT / "artifacts" / "golden_vectors.json",
        REPO_ROOT / "artifacts" / "golden_vectors.json.sha256",
    ).ok
