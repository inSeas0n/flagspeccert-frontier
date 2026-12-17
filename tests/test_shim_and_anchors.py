"""Law 5A1 drop-in shim ingestion, Lean emitter, CLI, and Channel-1 anchor audit tests."""

from __future__ import annotations

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import sparse

from flagspeccert.cli import main as cli_main
from flagspeccert.lean_emitter import (
    emit_cheeger_cut_lean,
    emit_lovasz_dual_lean,
    emit_ramanujan_lift_lean,
)
from flagspeccert.local_anchor_audit import run_all_channel1_audits
from flagspeccert.lovasz_theta import build_c5_canonical_dual, complete_graph, cycle_graph
from flagspeccert.ramanujan_lift import ramanujan_defect_matrix
from flagspeccert.rat_ldlt import exact_ldlt_factor
from flagspeccert.shim import audit_graph, ingest_egraph_dump, ingest_graph, ingest_tanner_matrix

REPO_ROOT = Path(__file__).resolve().parent.parent


class _DuckNetworkXGraph:
    """Minimal NetworkX-compatible duck-typed graph object for Law 5A1 testing."""

    name = "duck_c5"

    def nodes(self) -> list[str]:
        return ["a", "b", "c", "d", "e"]

    def edges(self) -> list[tuple[str, str]]:
        return [("a", "b"), ("b", "c"), ("c", "d"), ("d", "e"), ("e", "a")]


def test_law_5a1_shim_ingests_all_formats() -> None:
    # 1. NetworkX-like duck typing
    g_nx = ingest_graph(_DuckNetworkXGraph())
    assert g_nx.n == 5 and g_nx.num_edges == 5

    # 2. SciPy sparse matrix
    adj = np.array(
        [[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]],
        dtype=np.float64,
    )
    g_sp = ingest_graph(sparse.csr_matrix(adj), name="sparse_c4")
    assert g_sp.n == 4 and g_sp.num_edges == 4

    # 3. NumPy dense adjacency
    g_np = ingest_graph(adj, name="dense_c4")
    assert g_np.n == 4 and g_np.num_edges == 4

    # 4. JSON string payload
    js = json.dumps({"name": "json_c5", "n": 5, "edges": [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0]]})
    g_js = ingest_graph(js)
    assert g_js.n == 5 and g_js.num_edges == 5

    # 5. GF(2) parity-check Tanner matrix (3 checks x 4 qubits -> 7-vertex bipartite graph)
    h_mat = [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]]
    g_tan = ingest_tanner_matrix(h_mat, name="tiny_tanner")
    assert g_tan.n == 7 and g_tan.num_edges == 6

    # 6. E-graph union/edge dump
    g_eg = ingest_egraph_dump(
        {
            "nodes": ["e0", "e1", "e2", "e3"],
            "unions": [("e0", "e1")],
            "edges": [("e1", "e2"), ("e2", "e3"), ("e3", "e0")],
        },
        name="tiny_egraph",
    )
    assert g_eg.n == 4 and g_eg.num_edges == 4

    # Unified audit_graph on C5 (triangle-free, Lovasz-Theta, Cheeger)
    rep = audit_graph(g_nx, run_lovasz=True, run_local_flag=True, run_cheeger=True)
    assert rep["ok"] is True
    assert rep["lovasz_theta"]["alpha_upper_floor"] == 2


def test_channel1_read_only_anchors_synthetic_fallback_clean() -> None:
    """Channel-1 audits succeed with 0 external writes even without local anchor env vars."""
    res = run_all_channel1_audits(qldpc_root="", egglog_root="", spherical_root="")
    assert res["ok"] is True
    assert res["read_only"] is True
    assert res["external_writes"] == 0
    assert res["qldpc_frontier"]["ok"] is True
    assert res["dred_egglog"]["ok"] is True
    assert res["spherical_codes_records"]["ok"] is True


def test_lean_emitter_generates_valid_pure_init_source() -> None:
    c5, lam, m = build_c5_canonical_dual()
    defect = [[(lam if i == j else Fraction(0)) - m[i][j] for j in range(5)] for i in range(5)]
    ldlt = exact_ldlt_factor(defect)
    assert ldlt.ok and ldlt.lower is not None and ldlt.diag is not None
    src_lov = emit_lovasz_dual_lean("TestC5Cert", c5, lam, m, ldlt.lower, ldlt.diag)
    assert "import FlagSpecCert" in src_lov
    assert "verifyLovaszDual" in src_lov
    assert "Classical" not in src_lov and "Mathlib" not in src_lov

    k4 = complete_graph(4)
    r_def = ramanujan_defect_matrix(k4, {(0, 1)}, degree=3)
    r_ldlt = exact_ldlt_factor(r_def)
    assert r_ldlt.ok and r_ldlt.lower is not None and r_ldlt.diag is not None
    src_ram = emit_ramanujan_lift_lean("TestK4Lift", k4, 3, {(0, 1)}, r_ldlt.lower, r_ldlt.diag)
    assert "verifyRamanujanLift" in src_ram

    src_ch = emit_cheeger_cut_lean("TestC4Cut", cycle_graph(4), {0, 2}, Fraction(1))
    assert "verifyCheegerCutBound" in src_ch


def test_cli_verify_golden_entrypoint() -> None:
    rc = cli_main(
        ["verify-golden", "--golden", str(REPO_ROOT / "artifacts" / "golden_vectors.json")]
    )
    assert rc == 0

    proc = subprocess.run(
        [sys.executable, "-m", "flagspeccert.cli", "certify-cheeger", "c4"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0
    data = json.loads(proc.stdout)
    assert data["ok"] is True
    assert data["is_bipartite"] is True
    assert data["exact_cut_rayleigh_rhs"] == "1"
