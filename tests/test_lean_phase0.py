"""Sequential Pure-Init Lean 4.37.0 phase-0 verification tests.

Runs Lake / Lean strictly sequentially (never concurrently) to guarantee zero
stale .olean races across FlagSpecCert, Challenge, VerifyAxioms, EmitGoldenVectors,
and all 10 genuine kernel-refuted negative controls (lean/neg/neg_01..neg_10.lean).
"""

from __future__ import annotations

import os
import re
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"

FORBIDDEN_AXIOMS = (
    "Classical.choice",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["ELAN_NO_UPDATE"] = "1"
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.37.0"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_build_and_verify_axioms_sequential() -> None:
    """Verify full Lake build + VerifyAxioms strict constructive axiom budget."""
    proc = subprocess.run(
        [
            "lake",
            "build",
            "FlagSpecCert",
            "Challenge",
            "VerifyAxioms",
            "--",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "-D",
            "linter.unusedSimpArgs=true",
            "-D",
            "linter.unusedVariables=true",
        ],
        cwd=str(LEAN_DIR),
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}"

    ax_proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(LEAN_DIR),
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert ax_proc.returncode == 0, f"VerifyAxioms failed:\n{ax_proc.stdout}\n{ax_proc.stderr}"
    combined = ax_proc.stdout + "\n" + ax_proc.stderr
    for bad in FORBIDDEN_AXIOMS:
        assert bad not in combined, f"Forbidden axiom {bad} detected in VerifyAxioms!"
    lines = [ln for ln in combined.splitlines() if "depends on" in ln]
    assert len(lines) >= 60, f"Expected >= 60 audited theorems, found {len(lines)}"


def test_lean_challenge_guard_msgs_clean() -> None:
    """Verify Day-0 Palomar Challenge.lean elaborates cleanly under strict warnings."""
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "Challenge.lean",
        ],
        cwd=str(LEAN_DIR),
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Challenge.lean failed:\n{proc.stdout}\n{proc.stderr}"


def test_lean_ten_negative_controls_fail_genuinely() -> None:
    """All 10 lean/neg/neg_01..10.lean controls MUST fail genuine kernel elaboration (rc=1)."""
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10
    for nf in neg_files:
        proc = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf.relative_to(LEAN_DIR)),
            ],
            cwd=str(LEAN_DIR),
            env=_lean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        msg = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 1, f"{nf.name} unexpectedly exited {proc.returncode}: {msg}"
        assert "proved that the proposition" in msg, f"{nf.name} did not fail genuine decide: {msg}"
        assert not re.search(r"unknown identifier|bad import|expected token", msg, re.IGNORECASE), (
            f"{nf.name} failed on syntax/import instead of kernel elaboration: {msg}"
        )
