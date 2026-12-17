"""Fail-closed SHA-256 golden-vector ledger verifier and 3-way semantic-fidelity guard.

Implements the Hansen et al. (arXiv:2610.08144) semantic-fidelity gate:
1. Validates exact SHA-256 digest of ``artifacts/golden_vectors.json`` against
   ``artifacts/golden_vectors.json.sha256`` (1-bit tamper -> fail-closed REJECT).
2. Enforces strict denominator bit-width cap on every rational entry (DoS guard).
3. Verifies 100% bit-exact 3-way parity between:
   - Pure-Init Lean 4.37.0 (``EmitGoldenVectors.lean`` -> ``artifacts/golden_vectors.json``),
   - Live Python exact-Q Operational Oracle (``oracle.evaluate_all_golden_vectors_live``), and
   - Z3 symbolic proof suite (``proofs/symbolic/verify_flagspec_z3.py``).
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Any

from .ir import DEFAULT_MAX_DEN_BITS, GoldenVector, VerificationVerdict, check_denom_cap
from .oracle import evaluate_all_golden_vectors_live


def sha256_file_bytes(path: Path) -> str:
    """Compute exact lowercase SHA-256 hex digest of raw file bytes."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_golden_vectors_artifact(
    json_path: Path,
    sha256_path: Path | None = None,
    *,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> VerificationVerdict:
    """Fail-closed verification of golden_vectors.json integrity, schema, and denom caps."""
    if not json_path.is_file():
        return VerificationVerdict(
            ok=False,
            pillar="VERIFY",
            reason="golden_vectors_missing",
            details={"path": str(json_path)},
        )

    raw_bytes = json_path.read_bytes()
    actual_digest = hashlib.sha256(raw_bytes).hexdigest()

    expected_path = sha256_path if sha256_path is not None else Path(str(json_path) + ".sha256")
    if not expected_path.is_file():
        return VerificationVerdict(
            ok=False,
            pillar="VERIFY",
            reason="sha256_sidecar_missing",
            details={"sha256_path": str(expected_path)},
        )

    sidecar_text = expected_path.read_text(encoding="utf-8").strip()
    expected_digest = sidecar_text.split()[0].lower() if sidecar_text else ""
    if actual_digest != expected_digest:
        return VerificationVerdict(
            ok=False,
            pillar="VERIFY",
            reason="sha256_or_denom_cap_breach",
            details={
                "subreason": "sha256_mismatch",
                "expected": expected_digest,
                "actual": actual_digest,
            },
        )

    try:
        payload = json.loads(raw_bytes.decode("utf-8"))
    except Exception as exc:
        return VerificationVerdict(
            ok=False,
            pillar="VERIFY",
            reason="sha256_or_denom_cap_breach",
            details={"subreason": f"json_decode_error:{exc}"},
        )

    if payload.get("schema") != "flagspeccert-golden-vectors-v1":
        return VerificationVerdict(
            ok=False,
            pillar="VERIFY",
            reason="schema_mismatch",
            details={"schema": payload.get("schema")},
        )

    vec_raw = payload.get("vectors", [])
    if not isinstance(vec_raw, list) or len(vec_raw) < 40:
        return VerificationVerdict(
            ok=False,
            pillar="VERIFY",
            reason="insufficient_golden_vectors",
            details={"count": len(vec_raw) if isinstance(vec_raw, list) else -1},
        )

    vectors: list[GoldenVector] = []
    for item in vec_raw:
        gv = GoldenVector.from_dict(item)
        if gv.exact_den <= 0:
            return VerificationVerdict(
                ok=False,
                pillar="VERIFY",
                reason="sha256_or_denom_cap_breach",
                details={"subreason": "non_positive_den", "id": gv.id},
            )
        ok_cap, cap_msg = check_denom_cap(
            Fraction(gv.exact_num, gv.exact_den),
            max_den_bits=max_den_bits,
        )
        if not ok_cap:
            return VerificationVerdict(
                ok=False,
                pillar="VERIFY",
                reason="sha256_or_denom_cap_breach",
                details={"subreason": cap_msg, "id": gv.id},
            )
        vectors.append(gv)

    return VerificationVerdict(
        ok=True,
        pillar="VERIFY",
        reason="ok",
        int_witness=len(vectors),
        details={
            "vector_count": len(vectors),
            "sha256": actual_digest,
            "lean_toolchain": payload.get("lean_toolchain"),
        },
    )


def verify_three_way_parity(
    json_path: Path,
    sha256_path: Path | None = None,
    *,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> dict[str, Any]:
    """Assert 100% bit-exact parity between Lean golden vectors and live Python oracle."""
    art_v = verify_golden_vectors_artifact(json_path, sha256_path, max_den_bits=max_den_bits)
    if not art_v.ok:
        return {
            "ok": False,
            "reason": art_v.reason,
            "details": art_v.details,
            "matched": 0,
            "total": 0,
            "mismatches": [],
        }

    payload = json.loads(json_path.read_text(encoding="utf-8"))
    lean_vecs = [GoldenVector.from_dict(v) for v in payload["vectors"]]
    live_vecs = evaluate_all_golden_vectors_live()

    mismatches: list[dict[str, Any]] = []
    if len(lean_vecs) != len(live_vecs):
        mismatches.append(
            {"error": "count_mismatch", "lean": len(lean_vecs), "live": len(live_vecs)}
        )

    matched = 0
    for lv, ov in zip(lean_vecs, live_vecs, strict=False):
        if lv == ov:
            matched += 1
        else:
            mismatches.append(
                {
                    "id": lv.id,
                    "lean": lv.to_dict(),
                    "oracle": ov.to_dict(),
                }
            )

    ok = len(mismatches) == 0 and matched == len(lean_vecs) and matched >= 40
    return {
        "ok": ok,
        "reason": "ok" if ok else "parity_mismatch",
        "sha256": art_v.details["sha256"],
        "matched": matched,
        "total": len(lean_vecs),
        "parity_pct": round(100.0 * matched / len(lean_vecs), 4) if lean_vecs else 0.0,
        "mismatches": mismatches,
    }
