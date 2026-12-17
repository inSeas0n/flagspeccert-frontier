# AGENTS.md — FlagSpecCert v1.0.0

## Non-Negotiable Invariants
1. **Zero-Float TCB (`src/flagspeccert/rat_ldlt.py`, `lean/FlagSpecCert/`):** Never allow `float` arithmetic inside exact verification functions. Clarabel/NumPy/SciPy are strictly untrusted discovery oracles; every certificate must pass exact `Fraction` / `RatQ` `LDL^T` (`D >= 0`) and denominator-cap checks fail-closed.
2. **Pure-Init Constructive Lean `4.37.0`:** Zero Mathlib, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `bv_decide`, zero `grind`. Allowed axioms strictly `<= {propext, Quot.sound}`.
3. **Sequential Lean Execution (`concurrency: 1`):** Always run `lake build`, `VerifyAxioms.lean`, `Challenge.lean`, `EmitGoldenVectors.lean`, `lean/neg/*.lean`, and `pytest tests/test_lean_phase0.py` sequentially from `lean/` so `VerifyAxioms` never reads stale `.olean` artifacts.
4. **Zero-GPU & Read-Only Anchors:** Run with `CUDA_VISIBLE_DEVICES=-1`. Channel-1 local anchor audits (`local_anchor_audit.py`) open external directories strictly read-only via optional env vars (`FLAGSPECCERT_QLDPC_ROOT`, `FLAGSPECCERT_EGGLOG_ROOT`, `FLAGSPECCERT_SPHERICAL_ROOT`) with deterministic fallback; never commit machine-local paths.

## Standard Verification Sequence
```bash
cd lean && lake build FlagSpecCert Challenge VerifyAxioms -- -D warningAsError=true -D warn.sorry=true -D linter.unusedSimpArgs=true -D linter.unusedVariables=true
cd lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
cd lean && lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean
cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
uv run python proofs/symbolic/verify_flagspec_z3.py
uv run python bench/run_all_suites.py
uv run pytest -v
uv run ruff check . && uv run ty check
```
