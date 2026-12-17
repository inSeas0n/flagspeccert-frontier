"""Pillar 1 (FS1a / FS1b + BUG1a / BUG1b): Exact Rational Razborov Flag Algebras.

Provides zero-float exact rational verification for:
- FS1a: Mantel chain-rule identity and Cauchy-Schwarz PSD inequality
  ``1/2 - p(K_2) = (1/2) [[(e_1 - e_0)^2]] + (1/3) p(F_1)``.
- FS1b: General multi-block exact rational ``L D L^T`` Razborov flag certificates
  (K4-free Turan ``<= 2/3``, Erdos pentagon ``<= 24/625`` + C5 blowup tightness).
- BUG1a / BUG1b: Fail-closed rejection of broken normalization, dropped CS-PSD,
  or indefinite Gram blocks carrying any negative diagonal pivot ``d_i < 0``.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ._flag_certs_data import FLAG_CERTS_DATA
from .ir import DEFAULT_MAX_DEN_BITS, VerificationVerdict, pair_to_rat
from .rat_ldlt import (
    RatMatrix,
    RatVector,
    frob_inner_exact,
    verify_ldlt_exact,
)


@dataclass(frozen=True)
class FlagBlockCertificate:
    """Single rooted flag-algebra Cauchy-Schwarz PSD block."""

    block_name: str
    dim: int
    tensor: list[RatMatrix]  # tensor[g] is dim x dim
    q_mat: RatMatrix
    lower: RatMatrix
    diag: RatVector


@dataclass(frozen=True)
class MultiBlockFlagCertificate:
    """Multi-block Razborov flag-algebra upper bound certificate."""

    name: str
    bound: Fraction
    objective: RatVector  # length num_flags
    blocks: tuple[FlagBlockCertificate, ...]
    slacks: RatVector | None = None


def mantel_edge_density(p0: Fraction, p1: Fraction, p2: Fraction) -> Fraction:
    """Chain-rule edge density ``p(K_2) = (1/3) p(F_1) + (2/3) p(F_2)``."""
    return Fraction(1, 3) * p1 + Fraction(2, 3) * p2


def mantel_cs_unlabel(p0: Fraction, p1: Fraction, p2: Fraction) -> Fraction:
    """Rooted unlabeling ``[[(e_1 - e_0)^2]] = p(F_0) - (1/3) p(F_1) - (1/3) p(F_2)``."""
    return p0 - Fraction(1, 3) * p1 - Fraction(1, 3) * p2


def verify_mantel_certificate(
    p0: Fraction,
    p1: Fraction,
    p2: Fraction,
    *,
    require_cs_psd: bool = True,
) -> VerificationVerdict:
    """Verify exact Mantel Chain-Rule + Cauchy-Schwarz PSD certificate (FS1a).

    Rejects fail-closed on negative densities, broken normalization
    ``p0 + p1 + p2 != 1`` (BUG1a), or violated CS-PSD ``[[(e_1 - e_0)^2]] < 0``.
    """
    if p0 < 0 or p1 < 0 or p2 < 0:
        return VerificationVerdict(
            ok=False,
            pillar="BUG1a",
            reason="flag_negative_density",
            exact_value=mantel_edge_density(p0, p1, p2),
            details={"p0": str(p0), "p1": str(p1), "p2": str(p2)},
        )
    norm_sum = p0 + p1 + p2
    edge_d = mantel_edge_density(p0, p1, p2)
    cs_val = mantel_cs_unlabel(p0, p1, p2)
    if norm_sum != 1:
        return VerificationVerdict(
            ok=False,
            pillar="BUG1a",
            reason="flag_chain_rule_or_psd_missing",
            exact_value=edge_d,
            int_witness=0,
            details={"norm_sum": str(norm_sum), "p_k2": str(edge_d)},
        )
    if not require_cs_psd or cs_val < 0:
        return VerificationVerdict(
            ok=False,
            pillar="BUG1a",
            reason="flag_cs_psd_violated",
            exact_value=edge_d,
            int_witness=0,
            details={"cs_unlabel": str(cs_val), "p_k2": str(edge_d)},
        )
    # Exact algebraic Mantel identity check
    lhs = Fraction(1, 2) - edge_d
    rhs = Fraction(1, 2) * cs_val + Fraction(1, 3) * p1
    if lhs != rhs or edge_d > Fraction(1, 2):
        return VerificationVerdict(
            ok=False,
            pillar="BUG1a",
            reason="mantel_identity_mismatch",
            exact_value=edge_d,
        )
    return VerificationVerdict(
        ok=True,
        pillar="FS1a",
        reason="ok",
        exact_value=edge_d,
        int_witness=1 if edge_d > 0 else 0,
        details={
            "p_k2": str(edge_d),
            "cs_unlabel": str(cs_val),
            "slack_half_minus_pk2": str(lhs),
        },
    )


def verify_multi_block_flag_cert(
    cert: MultiBlockFlagCertificate,
    *,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> VerificationVerdict:
    """Zero-float exact rational verifier for multi-block Razborov PSD certificates (FS1b)."""
    num_flags = len(cert.objective)
    if num_flags == 0:
        return VerificationVerdict(ok=False, pillar="FS1b", reason="empty_flag_basis")

    for idx, blk in enumerate(cert.blocks):
        if len(blk.tensor) != num_flags:
            return VerificationVerdict(
                ok=False,
                pillar="FS1b",
                reason=f"block_{idx}_tensor_flag_count_mismatch",
            )
        ldlt = verify_ldlt_exact(blk.q_mat, blk.lower, blk.diag, max_den_bits=max_den_bits)
        if not ldlt.ok:
            return VerificationVerdict(
                ok=False,
                pillar="BUG1b",
                reason=ldlt.reason,
                exact_value=ldlt.failing_pivot,
                int_witness=idx,
                details={
                    "block": blk.block_name,
                    "failing_index": ldlt.failing_index,
                    "failing_pivot": str(ldlt.failing_pivot)
                    if ldlt.failing_pivot is not None
                    else None,
                    "counterexample_quad": str(ldlt.counterexample_quad)
                    if ldlt.counterexample_quad is not None
                    else None,
                },
            )

    computed_slacks: list[Fraction] = []
    for g in range(num_flags):
        cs_g = Fraction(0)
        for blk in cert.blocks:
            cs_g += frob_inner_exact(blk.q_mat, blk.tensor[g])
        slack_g = cert.bound - cert.objective[g] - cs_g
        if slack_g < 0:
            return VerificationVerdict(
                ok=False,
                pillar="BUG1a",
                reason="flag_negative_slack",
                exact_value=slack_g,
                int_witness=g,
                details={"flag_index": g, "slack": str(slack_g)},
            )
        if cert.slacks is not None and cert.slacks[g] != slack_g:
            return VerificationVerdict(
                ok=False,
                pillar="BUG1a",
                reason="flag_slack_mismatch",
                exact_value=slack_g,
                int_witness=g,
            )
        computed_slacks.append(slack_g)

    min_slack = min(computed_slacks)
    tight_count = sum(1 for s in computed_slacks if s == 0)
    return VerificationVerdict(
        ok=True,
        pillar="FS1b",
        reason="ok",
        exact_value=cert.bound,
        int_witness=num_flags,
        details={
            "name": cert.name,
            "num_flags": num_flags,
            "num_blocks": len(cert.blocks),
            "tight_flags": tight_count,
            "min_slack": str(min_slack),
        },
    )


def _load_embedded_cert(key: str, name: str, bound: Fraction) -> MultiBlockFlagCertificate:
    raw: dict[str, Any] = FLAG_CERTS_DATA[key]
    obj = [pair_to_rat(p) for p in raw["obj"]]
    blocks: list[FlagBlockCertificate] = []
    for idx, b in enumerate(raw["blocks"]):
        tensor = [[[pair_to_rat(cell) for cell in row] for row in mat] for mat in b["T"]]
        q_mat = [[pair_to_rat(cell) for cell in row] for row in b["Q"]]
        lower = [[pair_to_rat(cell) for cell in row] for row in b["L"]]
        diag = [pair_to_rat(v) for v in b["D"]]
        blocks.append(
            FlagBlockCertificate(
                block_name=f"{key}_block_{idx}",
                dim=int(b["k"]),
                tensor=tensor,
                q_mat=q_mat,
                lower=lower,
                diag=diag,
            )
        )
    slacks = [pair_to_rat(v) for v in raw["slacks"]] if "slacks" in raw else None
    return MultiBlockFlagCertificate(
        name=name,
        bound=bound,
        objective=obj,
        blocks=tuple(blocks),
        slacks=slacks,
    )


def load_k4_free_turan_cert() -> MultiBlockFlagCertificate:
    """Return the embedded exact rational K4-free Turan ``<= 2/3`` flag certificate."""
    return _load_embedded_cert("k4", "k4_free_turan_2_3", Fraction(2, 3))


def load_erdos_pentagon_cert() -> MultiBlockFlagCertificate:
    """Return the embedded exact rational Erdos pentagon ``<= 24/625`` flag certificate."""
    return _load_embedded_cert("c5", "erdos_pentagon_24_625", Fraction(24, 625))


def verify_k4_free_turan() -> VerificationVerdict:
    """Certify K4-free edge density ``<= 2/3`` via exact rational multi-block LDL^T."""
    return verify_multi_block_flag_cert(load_k4_free_turan_cert())


def verify_erdos_pentagon() -> VerificationVerdict:
    """Certify Erdos pentagon bound ``pi(C_5; K_3) <= 24/625`` via 3-block exact LDL^T."""
    return verify_multi_block_flag_cert(load_erdos_pentagon_cert())


def verify_c5_blowup_tightness() -> VerificationVerdict:
    """Certify that balanced C5 blowup attains ``p(C_5) = 24/625`` exactly."""
    raw = FLAG_CERTS_DATA["c5"]
    obj = [pair_to_rat(p) for p in raw["obj"]]
    c5_dens = [pair_to_rat(p) for p in raw["c5_dens"]]
    if sum(c5_dens, Fraction(0)) != 1:
        return VerificationVerdict(ok=False, pillar="FS1b", reason="c5_dens_not_normalized")
    achieved = sum((o * d for o, d in zip(obj, c5_dens, strict=True)), Fraction(0))
    ok = achieved == Fraction(24, 625)
    return VerificationVerdict(
        ok=ok,
        pillar="FS1b",
        reason="ok" if ok else "c5_blowup_mismatch",
        exact_value=achieved,
        int_witness=5,
        details={"achieved_c5_density": str(achieved)},
    )


def verify_mantel_finite_graph(n: int, edges: Sequence[tuple[int, int]]) -> VerificationVerdict:
    """Certify finite Mantel inequality ``4 |E| <= n^2`` on a triangle-free graph."""
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for u in range(n):
        for v in adj[u]:
            if v > u:
                common = adj[u].intersection(adj[v])
                for w in common:
                    if w > v:
                        return VerificationVerdict(
                            ok=False,
                            pillar="BUG2b",
                            reason="triangle_witness_detected",
                            details={"triangle": [u, v, w]},
                        )
    m = sum(len(s) for s in adj) // 2
    ok = 4 * m <= n * n
    ratio = Fraction(2 * m, n * n) if n > 0 else Fraction(0)
    return VerificationVerdict(
        ok=ok,
        pillar="FS1a",
        reason="ok" if ok else "mantel_violated",
        exact_value=ratio,
        int_witness=m,
        details={"n": n, "edges": m, "four_m": 4 * m, "n_sq": n * n},
    )
