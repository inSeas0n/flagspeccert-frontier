"""Canonical FlagSpecCert v1.0.0 Intermediate Representation (FlagSpecIR).

All mathematical payloads inside the trusted computing base (TCB) use exact
arbitrary-precision Python ``int`` and ``fractions.Fraction`` values — never
floating-point numbers.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

DEFAULT_MAX_DEN_BITS: int = 256
DEFAULT_MAX_DEN: int = 10**18


def rat_to_pair(value: Fraction) -> tuple[int, int]:
    """Return canonical reduced ``(numerator, denominator)`` pair with ``den > 0``."""
    return (int(value.numerator), int(value.denominator))


def pair_to_rat(pair: tuple[int, int] | list[int]) -> Fraction:
    """Reconstruct an exact ``Fraction`` from a ``[num, den]`` pair."""
    if len(pair) != 2:
        raise ValueError(f"Expected 2-element rational pair, got {pair!r}")
    num, den = int(pair[0]), int(pair[1])
    if den <= 0:
        raise ValueError(f"Denominator must be strictly positive, got {den}")
    return Fraction(num, den)


def check_denom_cap(
    value: Fraction,
    *,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
    max_den: int | None = None,
) -> tuple[bool, str]:
    """Fail-closed denominator bit-width & magnitude guard against DoS payloads."""
    den = int(value.denominator)
    if den <= 0:
        return (False, f"non_positive_denominator:{den}")
    if den.bit_length() > max_den_bits:
        return (False, f"denom_bits_exceeded:{den.bit_length()}>{max_den_bits}")
    if max_den is not None and den > max_den:
        return (False, f"denom_value_exceeded:{den}>{max_den}")
    return (True, "ok")


def canonical_json_bytes(payload: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON encoding (LF, sorted keys)."""
    text = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return (text + "\n").encode("utf-8")


def canonical_sha256(payload: Any) -> str:
    """Deterministic SHA-256 hex digest of a canonical JSON payload."""
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


@dataclass(frozen=True)
class GraphSpec:
    """Canonical finite simple undirected graph on ``{0, ..., n - 1}``."""

    name: str
    n: int
    edges: tuple[tuple[int, int], ...]

    def __post_init__(self) -> None:
        if self.n < 0:
            raise ValueError(f"Vertex count must be non-negative, got {self.n}")
        cleaned: set[tuple[int, int]] = set()
        for u, v in self.edges:
            ui, vi = int(u), int(v)
            if not (0 <= ui < self.n and 0 <= vi < self.n):
                raise ValueError(f"Edge ({ui}, {vi}) out of bounds for n={self.n}")
            if ui == vi:
                raise ValueError(f"Self-loop ({ui}, {vi}) forbidden in simple graph")
            a, b = (ui, vi) if ui < vi else (vi, ui)
            cleaned.add((a, b))
        object.__setattr__(self, "edges", tuple(sorted(cleaned)))

    @property
    def num_edges(self) -> int:
        return len(self.edges)

    def adj_sets(self) -> list[set[int]]:
        adj: list[set[int]] = [set() for _ in range(self.n)]
        for u, v in self.edges:
            adj[u].add(v)
            adj[v].add(u)
        return adj

    def adj_matrix_bool(self) -> list[list[bool]]:
        mat = [[False] * self.n for _ in range(self.n)]
        for u, v in self.edges:
            mat[u][v] = True
            mat[v][u] = True
        return mat

    def degrees(self) -> list[int]:
        deg = [0] * self.n
        for u, v in self.edges:
            deg[u] += 1
            deg[v] += 1
        return deg

    def max_degree(self) -> int:
        return max(self.degrees(), default=0)

    def regular_degree(self) -> int | None:
        degs = self.degrees()
        if not degs:
            return 0
        d0 = degs[0]
        return d0 if all(d == d0 for d in degs) else None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "n": self.n,
            "edges": [[u, v] for u, v in self.edges],
        }


@dataclass(frozen=True)
class VerificationVerdict:
    """Uniform fail-closed certificate verification verdict."""

    ok: bool
    pillar: str
    reason: str
    exact_value: Fraction | None = None
    int_witness: int = 0
    details: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "ok": self.ok,
            "pillar": self.pillar,
            "reason": self.reason,
            "int_witness": self.int_witness,
            "details": self.details,
        }
        if self.exact_value is not None:
            out["exact_num"] = int(self.exact_value.numerator)
            out["exact_den"] = int(self.exact_value.denominator)
            out["exact_str"] = str(self.exact_value)
        return out


@dataclass(frozen=True)
class GoldenVector:
    """Canonical 3-way semantic-fidelity parity vector matching EmitGoldenVectors.lean."""

    id: str
    pillar: str
    verdict: bool
    exact_num: int
    exact_den: int
    int_witness: int
    tag: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "pillar": self.pillar,
            "verdict": self.verdict,
            "exact_num": self.exact_num,
            "exact_den": self.exact_den,
            "int_witness": self.int_witness,
            "tag": self.tag,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> GoldenVector:
        return cls(
            id=str(data["id"]),
            pillar=str(data["pillar"]),
            verdict=bool(data["verdict"]),
            exact_num=int(data["exact_num"]),
            exact_den=int(data["exact_den"]),
            int_witness=int(data["int_witness"]),
            tag=str(data["tag"]),
        )
