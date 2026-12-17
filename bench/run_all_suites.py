"""FlagSpecCert v1.0.0 — Four-Suite 0 B-GPU Benchmark & 12-Attack Red-Team Runner.

Executes:
- Suite A: Extremal & Local Flag Certificates (Mantel, Erdos C5 24/625, K4-free 2/3,
  Clebsch Cl[k] for k=1..4) + 100% 3-way bit-exact parity (Lean <-> Python/Z3 <-> Oracle).
- Suite B: Lovasz-Theta Clarabel discovery -> exact-Q LDL^T on C5, Petersen, Clebsch,
  Paley(13, 17), and Erdos-Renyi G(n, 1/2) (n=16, 24, 32).
- Suite C: Ramanujan 2-lift towers (K4, Petersen, K6), Hilbert-modular mod-2^n check,
  switching-gauge deduplication, and colorable 2D Garland trickle-down certificates.
- Suite D: Strictly read-only Channel-1 audits (qldpc-frontier BB72/BB144, dred-egglog,
  spherical-codes-records) resolved via env vars (0 external writes, 0 hardcoded paths).
- Red-Team: 12/12 fail-closed adversarial attacks (ATK-01..ATK-12, 0 FN / 0 FP).

Writes ``artifacts/phase1_report.json`` (LF-normalized).
"""

from __future__ import annotations

import importlib.util
import json
import os
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "src"))

from flagspeccert.cheeger_tau import (  # noqa: E402
    broken_cut_rayleigh_rhs,
    verify_cheeger_cut_bound,
    verify_tau_report,
)
from flagspeccert.flag_algebra import (  # noqa: E402
    verify_c5_blowup_tightness,
    verify_erdos_pentagon,
    verify_k4_free_turan,
    verify_mantel_certificate,
)
from flagspeccert.local_anchor_audit import run_all_channel1_audits  # noqa: E402
from flagspeccert.local_flag import (  # noqa: E402
    LOCAL_FLAG_SIMPLE_BOUND,
    build_clebsch_graph,
    verify_clebsch_blowup,
    verify_clebsch_combinatorics,
    verify_local_flag_pentagon_bound,
)
from flagspeccert.lovasz_theta import (  # noqa: E402
    build_c5_canonical_dual,
    complete_graph,
    cycle_graph,
    erdos_renyi_graph,
    paley_graph,
    petersen_graph,
    serialize_lovasz_receipt,
    synthesize_lovasz_dual_clarabel,
    verify_lovasz_dual_exact,
)
from flagspeccert.ramanujan_lift import (  # noqa: E402
    build_octahedron_complex,
    build_ramanujan_lift_tower,
    canonicalize_switching_gauge,
    is_gauge_equivalent_to_neg_base,
    serialize_lift_receipt,
    verify_garland_link_complex,
    verify_h2_block_diag_exact,
    verify_hilbert_modular_tower_params,
    verify_ramanujan_lift_exact,
)
from flagspeccert.rat_ldlt import exact_ldlt_factor, verify_ldlt_exact  # noqa: E402
from flagspeccert.verify import (  # noqa: E402
    verify_golden_vectors_artifact,
    verify_three_way_parity,
)


def _load_z3_module() -> Any:
    z3_path = REPO_ROOT / "proofs" / "symbolic" / "verify_flagspec_z3.py"
    spec = importlib.util.spec_from_file_location("verify_flagspec_z3", z3_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["verify_flagspec_z3"] = mod
    spec.loader.exec_module(mod)
    return mod


def run_suite_a() -> dict[str, Any]:
    """Suite A: Extremal & Local Flag Certificates + 3-Way Semantic-Fidelity Parity."""
    t0 = time.perf_counter()
    mantel_v = verify_mantel_certificate(Fraction(1, 4), Fraction(0), Fraction(3, 4))
    k4_v = verify_k4_free_turan()
    c5_v = verify_erdos_pentagon()
    c5_tight = verify_c5_blowup_tightness()
    cl_v = verify_clebsch_combinatorics()
    blowups = [verify_clebsch_blowup(k, enumerate_graph=(k == 1)).to_dict() for k in (1, 2, 3, 4)]
    parity = verify_three_way_parity(REPO_ROOT / "artifacts" / "golden_vectors.json")
    z3_mod = _load_z3_module()
    z3_summary = z3_mod.summarize(z3_mod.run_all_checks())

    ok = (
        mantel_v.ok
        and k4_v.ok
        and c5_v.ok
        and c5_tight.ok
        and cl_v.ok
        and all(b["ok"] for b in blowups)
        and parity["ok"]
        and z3_summary["ok"]
    )
    return {
        "ok": ok,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "mantel": mantel_v.to_dict(),
        "k4_free_turan": k4_v.to_dict(),
        "erdos_pentagon": c5_v.to_dict(),
        "erdos_c5_blowup_tight": c5_tight.to_dict(),
        "clebsch_combinatorics": cl_v.to_dict(),
        "clebsch_blowups_k1_to_k4": blowups,
        "three_way_parity": parity,
        "z3_summary": {
            "ok": z3_summary["ok"],
            "passed": z3_summary["passed"],
            "total_checks": z3_summary["total_checks"],
            "by_pillar": z3_summary["by_pillar"],
        },
    }


def run_suite_b() -> dict[str, Any]:
    """Suite B: Lovasz-Theta Clarabel float64 discovery -> exact-Q LDL^T certification."""
    t0 = time.perf_counter()
    c5_g, c5_lam, c5_m = build_c5_canonical_dual()
    c5_canon = verify_lovasz_dual_exact(c5_g, c5_lam, c5_m)

    graphs = [
        cycle_graph(5),
        petersen_graph(),
        build_clebsch_graph(),
        paley_graph(13),
        paley_graph(17),
        erdos_renyi_graph(16, 0.5, seed=101),
        erdos_renyi_graph(24, 0.5, seed=202),
        erdos_renyi_graph(32, 0.5, seed=303),
    ]
    rows: list[dict[str, Any]] = []
    for g in graphs:
        rec = synthesize_lovasz_dual_clarabel(g, max_den=10_000)
        rows.append(serialize_lovasz_receipt(rec))

    ok = c5_canon.ok and all(r["ok"] for r in rows)
    return {
        "ok": ok,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "c5_canonical_9_4": c5_canon.to_dict(),
        "clarabel_to_exact_q": rows,
    }


def run_suite_c() -> dict[str, Any]:
    """Suite C: Ramanujan 2-Lift Towers, Hilbert-Modular Checks & Garland Links."""
    t0 = time.perf_counter()
    k4 = complete_graph(4)
    k4_1edge_h2 = verify_h2_block_diag_exact(k4, {(0, 1)})
    k4_1edge_v = verify_ramanujan_lift_exact(k4, {(0, 1)}, degree=3)

    # Switching-gauge deduplication check: K4 2-disjoint-edge trap == -A_K4
    _, canon_1edge = canonicalize_switching_gauge(k4, {(0, 1)})
    trap_is_neg_base = is_gauge_equivalent_to_neg_base(k4, {(0, 1), (2, 3)})
    trap_v = verify_ramanujan_lift_exact(k4, {(0, 1), (2, 3)}, degree=3)

    k4_tower = [
        serialize_lift_receipt(r) for r in build_ramanujan_lift_tower(k4, levels=2, seed=42)
    ]
    pet_tower = [
        serialize_lift_receipt(r)
        for r in build_ramanujan_lift_tower(petersen_graph(), levels=2, seed=77)
    ]
    k6_tower = [
        serialize_lift_receipt(r)
        for r in build_ramanujan_lift_tower(complete_graph(6), levels=2, seed=99)
    ]

    hilbert_p103 = verify_hilbert_modular_tower_params(103, 8)
    hilbert_p137 = verify_hilbert_modular_tower_params(137, 8)

    octa_n, octa_e, octa_t, octa_c = build_octahedron_complex()
    garland_0 = verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(0))
    garland_1_3 = verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(1, 3))

    ok = (
        k4_1edge_h2
        and k4_1edge_v.ok
        and len(canon_1edge) > 0
        and trap_is_neg_base
        and (not trap_v.ok)
        and all(r["ok"] for r in k4_tower)
        and all(r["ok"] for r in pet_tower)
        and all(r["ok"] for r in k6_tower)
        and hilbert_p103.ok
        and hilbert_p137.ok
        and garland_0.ok
        and garland_1_3.ok
    )
    return {
        "ok": ok,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "k4_1edge_h2_verified": k4_1edge_h2,
        "k4_1edge_cert": k4_1edge_v.to_dict(),
        "k4_2edge_trap_detected_as_neg_base": trap_is_neg_base,
        "k4_2edge_trap_rejected": not trap_v.ok,
        "k4_tower": k4_tower,
        "petersen_tower": pet_tower,
        "k6_tower": k6_tower,
        "hilbert_modular_p103": hilbert_p103.to_dict(),
        "hilbert_modular_p137": hilbert_p137.to_dict(),
        "garland_octahedron_gamma_0": garland_0.to_dict(),
        "garland_octahedron_gamma_1_3": garland_1_3.to_dict(),
    }


def run_suite_d() -> dict[str, Any]:
    """Suite D: Strictly Read-Only Channel-1 Audits (0 External Writes)."""
    t0 = time.perf_counter()
    res = run_all_channel1_audits()
    res["elapsed_ms"] = round((time.perf_counter() - t0) * 1000.0, 2)
    return res


def run_red_team_suite() -> dict[str, Any]:
    """Run all 12 adversarial attacks (ATK-01..ATK-12) and assert 0 FN / 0 FP."""
    t0 = time.perf_counter()
    attacks: list[dict[str, Any]] = []

    def record(
        atk_id: str, bug_class: str, blocked: bool, reason: str, detail: dict[str, Any]
    ) -> None:
        attacks.append(
            {
                "attack_id": atk_id,
                "bug_class": bug_class,
                "blocked": blocked,
                "reason": reason,
                "detail": detail,
            }
        )

    # ATK-01 (BUG1a): Broken normalization / dropped CS-PSD in Mantel
    v1 = verify_mantel_certificate(Fraction(1, 8), Fraction(0), Fraction(7, 8))
    record("ATK-01", "BUG1a", not v1.ok, v1.reason, v1.details)

    # ATK-02 (BUG1b): Negative diagonal pivot d_1 = -1/1000 in Cauchy-Schwarz Gram matrix
    m2 = [[Fraction(1), Fraction(1, 2)], [Fraction(1, 2), Fraction(249, 1000)]]
    l2 = [[Fraction(1), Fraction(0)], [Fraction(1, 2), Fraction(1)]]
    d2 = [Fraction(1), Fraction(-1, 1000)]
    r2 = verify_ldlt_exact(m2, l2, d2)
    record(
        "ATK-02",
        "BUG1b",
        not r2.ok,
        r2.reason,
        {"failing_index": r2.failing_index, "failing_pivot": str(r2.failing_pivot)},
    )

    # ATK-03 (BUG2a): Forged local flag ceiling 1/60 < 12/625
    cl = build_clebsch_graph()
    v3 = verify_local_flag_pentagon_bound(cl, claimed_ceiling=Fraction(1, 60))
    record("ATK-03", "BUG2a", not v3.ok, v3.reason, v3.details)

    # ATK-04 (BUG2b): Non-triangle-free K5 submitted to triangle-free local flag certifier
    v4 = verify_local_flag_pentagon_bound(
        complete_graph(5), claimed_ceiling=LOCAL_FLAG_SIMPLE_BOUND
    )
    record("ATK-04", "BUG2b", not v4.ok, v4.reason, v4.details)

    # ATK-05 (BUG3a): C5 Lovasz-Theta dual dropping single non-edge M[0,2] = 0
    c5, c5_lam, c5_m = build_c5_canonical_dual()
    m5 = [row[:] for row in c5_m]
    m5[0][2] = Fraction(0)
    m5[2][0] = Fraction(0)
    v5 = verify_lovasz_dual_exact(c5, c5_lam, m5)
    record("ATK-05", "BUG3a", not v5.ok, v5.reason, v5.details)

    # ATK-06 (BUG3b): Float64 near-PSD mirage (lambda_min = -1e-9) + asymmetric matrix
    mirage = exact_ldlt_factor([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1, 10**9)]])
    m6_asym = [row[:] for row in c5_m]
    m6_asym[1][0] = Fraction(0)
    v6_asym = verify_lovasz_dual_exact(c5, c5_lam, m6_asym)
    record(
        "ATK-06",
        "BUG3b",
        (not mirage.ok) and (not v6_asym.ok),
        "exact_rational_ldlt_or_symmetry_fail",
        {"mirage_reason": mirage.reason, "asym_reason": v6_asym.reason},
    )

    # ATK-07 (BUG4a): K4 2-disjoint-edge gauge trap
    k4 = complete_graph(4)
    v7 = verify_ramanujan_lift_exact(k4, {(0, 1), (2, 3)}, degree=3)
    record("ATK-07", "BUG4a", not v7.ok, v7.reason, v7.details)

    # ATK-08 (BUG4a): All-+1 trivial disconnected 2-lift of K4
    v8 = verify_ramanujan_lift_exact(k4, set(), degree=3)
    record("ATK-08", "BUG4a", not v8.ok, v8.reason, v8.details)

    # ATK-09 (BUG4b): Garland complex with gamma = 3/5 >= 1/2
    octa_n, octa_e, octa_t, octa_c = build_octahedron_complex()
    v9 = verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(3, 5))
    record("ATK-09", "BUG4b", not v9.ok, v9.reason, v9.details)

    # ATK-10 (BUG5a): Bipartite graph reporting naive 1 - lam_2 = 3/4 as tau
    c4 = cycle_graph(4)
    v10 = verify_tau_report(c4, Fraction(3, 4), lam2=Fraction(1, 4), lam_n=Fraction(2))
    record("ATK-10", "BUG5a", not v10.ok, v10.reason, v10.details)

    # ATK-11 (BUG5b): Cut-Rayleigh formula omitting -vol(S)/vol(Sbar) on C4
    broken_rhs = broken_cut_rayleigh_rhs(c4, {0, 2})
    v11 = verify_cheeger_cut_bound(c4, {0, 2}, Fraction(1), claimed_rhs=broken_rhs)
    record("ATK-11", "BUG5b", not v11.ok, v11.reason, v11.details)

    # ATK-12 (Tampered Receipt + Denom-Cap DoS): 1-bit mutation in golden_vectors.json
    orig_json = REPO_ROOT / "artifacts" / "golden_vectors.json"
    orig_sha = REPO_ROOT / "artifacts" / "golden_vectors.json.sha256"
    with tempfile.TemporaryDirectory() as td:
        tmp_json = Path(td) / "golden_vectors.json"
        raw = bytearray(orig_json.read_bytes())
        raw[-2] ^= 0x01  # 1-bit flip
        tmp_json.write_bytes(bytes(raw))
        v12_sha = verify_golden_vectors_artifact(tmp_json, orig_sha)
    # Plus denom-cap DoS check (2^300 denominator)
    dos_mat = [[Fraction(1, 1 << 300)]]
    v12_dos = exact_ldlt_factor(dos_mat, max_den_bits=256)
    record(
        "ATK-12",
        "TamperedReceipt",
        (not v12_sha.ok) and (not v12_dos.ok),
        "sha256_or_denom_cap_breach",
        {"sha_reason": v12_sha.reason, "dos_reason": v12_dos.reason},
    )

    # Positive controls (confirm 0 FP!)
    pos_controls = [
        verify_mantel_certificate(Fraction(1, 4), Fraction(0), Fraction(3, 4)).ok,
        verify_erdos_pentagon().ok,
        verify_clebsch_combinatorics().ok,
        verify_lovasz_dual_exact(c5, c5_lam, c5_m).ok,
        verify_ramanujan_lift_exact(k4, {(0, 1)}, degree=3).ok,
        verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(0)).ok,
        verify_cheeger_cut_bound(c4, {0, 2}, Fraction(1)).ok,
        verify_golden_vectors_artifact(orig_json, orig_sha).ok,
    ]
    blocked_count = sum(1 for a in attacks if a["blocked"])
    fp_count = sum(1 for ok in pos_controls if not ok)
    fn_count = len(attacks) - blocked_count

    return {
        "ok": blocked_count == 12 and fn_count == 0 and fp_count == 0,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "blocked": blocked_count,
        "total_attacks": len(attacks),
        "false_negatives": fn_count,
        "false_positives": fp_count,
        "positive_controls_passed": sum(1 for x in pos_controls if x),
        "positive_controls_total": len(pos_controls),
        "attacks": attacks,
    }


def main() -> int:
    t_start = time.perf_counter()
    sa = run_suite_a()
    sb = run_suite_b()
    sc = run_suite_c()
    sd = run_suite_d()
    rt = run_red_team_suite()
    report: dict[str, Any] = {
        "schema": "flagspeccert-phase1-report-v1",
        "version": "1.0.0",
        "zero_gpu_enforced": os.environ.get("CUDA_VISIBLE_DEVICES", "") == "-1",
        "suite_a_flags_and_parity": sa,
        "suite_b_lovasz_theta": sb,
        "suite_c_ramanujan_and_garland": sc,
        "suite_d_channel1_anchors": sd,
        "red_team_12_attacks": rt,
        "ok": bool(sa["ok"] and sb["ok"] and sc["ok"] and sd["ok"] and rt["ok"]),
        "total_elapsed_ms": round((time.perf_counter() - t_start) * 1000.0, 2),
    }

    out_path = REPO_ROOT / "artifacts" / "phase1_report.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"FlagSpecCert Phase-1 Report: ok={report['ok']} "
        f"(SuiteA={sa['ok']}, SuiteB={sb['ok']}, SuiteC={sc['ok']}, "
        f"SuiteD={sd['ok']}, RedTeam={rt['blocked']}/12, "
        f"total={report['total_elapsed_ms']:.1f} ms)"
    )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
