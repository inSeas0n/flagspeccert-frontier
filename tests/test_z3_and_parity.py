"""Z3 symbolic proof suite and 100% 3-way Lean <-> Python/Z3 <-> Live Oracle parity tests."""

from __future__ import annotations

import importlib.util
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent


def _load_z3_module() -> Any:
    z3_path = REPO_ROOT / "proofs" / "symbolic" / "verify_flagspec_z3.py"
    spec = importlib.util.spec_from_file_location("verify_flagspec_z3", z3_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["verify_flagspec_z3"] = mod
    spec.loader.exec_module(mod)
    return mod


from flagspeccert.flag_algebra import (  # noqa: E402
    verify_c5_blowup_tightness,
    verify_erdos_pentagon,
    verify_k4_free_turan,
    verify_mantel_certificate,
)
from flagspeccert.local_flag import (  # noqa: E402
    verify_clebsch_blowup,
    verify_clebsch_combinatorics,
)
from flagspeccert.lovasz_theta import (  # noqa: E402
    build_c5_canonical_dual,
    petersen_graph,
    synthesize_lovasz_dual_clarabel,
    verify_lovasz_dual_exact,
    verify_lovasz_weak_duality_exact,
)
from flagspeccert.ramanujan_lift import (  # noqa: E402
    build_octahedron_complex,
    verify_garland_link_complex,
    verify_h2_block_diag_exact,
    verify_ramanujan_lift_exact,
)
from flagspeccert.verify import verify_three_way_parity  # noqa: E402


def test_z3_symbolic_suite_passes_all_checks() -> None:
    """Assert >= 30 exact Z3 checks across FS1a-FS5b and BUG1a-BUG5b pass with 0 unknown."""
    z3_mod = _load_z3_module()
    results = z3_mod.run_all_checks()
    summary = z3_mod.summarize(results)
    assert summary["total_checks"] >= 30
    assert summary["failed"] == 0, f"Z3 failures: {[r for r in results if not r.passed]}"
    assert summary["ok"] is True
    for pillar in ("FS1", "FS2", "FS3", "FS4", "FS5"):
        assert summary["by_pillar"][pillar]["total"] >= 5
        assert summary["by_pillar"][pillar]["passed"] == summary["by_pillar"][pillar]["total"]


def test_three_way_bit_exact_parity_all_46_golden_vectors() -> None:
    """Assert 100% bit-exact agreement between EmitGoldenVectors.lean and live Python oracle."""
    res = verify_three_way_parity(REPO_ROOT / "artifacts" / "golden_vectors.json")
    assert res["ok"] is True, f"Parity mismatch: {res['mismatches']}"
    assert res["matched"] == 46
    assert res["total"] == 46
    assert res["parity_pct"] == 100.0


def test_exact_flag_and_clebsch_certificates() -> None:
    assert verify_mantel_certificate(Fraction(1, 4), Fraction(0), Fraction(3, 4)).ok
    assert verify_k4_free_turan().ok
    assert verify_erdos_pentagon().ok
    assert verify_c5_blowup_tightness().ok
    assert verify_clebsch_combinatorics().ok
    for k in (1, 2, 3, 4):
        assert verify_clebsch_blowup(k, enumerate_graph=(k == 1)).ok


def test_lovasz_clarabel_to_exact_q_and_weak_duality() -> None:
    c5, lam, m = build_c5_canonical_dual()
    assert verify_lovasz_dual_exact(c5, lam, m).ok
    # Primal X = (1/2) 1_{0,2} 1_{0,2}^T: trace=1, X_ij=0 on edges, <J, X> = 2 <= 9/4.
    x_primal = [
        [Fraction(1, 2) if (i in (0, 2) and j in (0, 2)) else Fraction(0) for j in range(5)]
        for i in range(5)
    ]
    wd = verify_lovasz_weak_duality_exact(c5, lam, m, x_primal)
    assert wd.ok and wd.exact_value == Fraction(1, 4)

    pet_rec = synthesize_lovasz_dual_clarabel(petersen_graph(), max_den=10_000)
    assert pet_rec.verdict.ok
    assert pet_rec.lam_rat is not None
    assert pet_rec.lam_rat == Fraction(4)


def test_ramanujan_h2_conjugation_and_garland() -> None:
    from flagspeccert.lovasz_theta import complete_graph

    k4 = complete_graph(4)
    assert verify_h2_block_diag_exact(k4, {(0, 1)})
    assert verify_ramanujan_lift_exact(k4, {(0, 1)}, degree=3).ok
    octa_n, octa_e, octa_t, octa_c = build_octahedron_complex()
    assert verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(0)).ok
    assert verify_garland_link_complex(octa_n, octa_e, octa_t, octa_c, Fraction(1, 3)).ok
