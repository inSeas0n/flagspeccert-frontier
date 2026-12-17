"""Standalone Pure-Init Lean 4.37.0 per-certificate witness emitter.

Emits self-contained, zero-Mathlib, zero-Classical.choice Lean 4.37.0 certificate
modules invoking ``FlagSpecCert.LovaszTheta.verifyLovaszDual``,
``FlagSpecCert.RamanujanLift.verifyRamanujanLift``, or
``FlagSpecCert.CheegerTau.verifyCheegerCutBound``.
"""

from __future__ import annotations

from fractions import Fraction

from .ir import GraphSpec
from .rat_ldlt import RatMatrix, RatVector


def _lean_rat(q: Fraction) -> str:
    num = int(q.numerator)
    den = int(q.denominator)
    if den == 1:
        if num == 0:
            return "zero"
        if num == 1:
            return "one"
        return f"ofInt ({num})" if num < 0 else f"ofInt {num}"
    num_s = f"({num})" if num < 0 else str(num)
    return f"mkQ {num_s} {den}"


def _lean_mat_def(name: str, n: int, mat: RatMatrix) -> str:
    lines = [f"def {name} (i j : Fin {n}) : RatQ :="]
    lines.append("  match i.val, j.val with")
    for i in range(n):
        for j in range(n):
            if mat[i][j] != 0:
                lines.append(f"  | {i}, {j} => {_lean_rat(mat[i][j])}")
    lines.append("  | _, _ => zero")
    return "\n".join(lines)


def _lean_vec_def(name: str, n: int, vec: RatVector) -> str:
    lines = [f"def {name} (i : Fin {n}) : RatQ :="]
    lines.append("  match i.val with")
    for i in range(n):
        if vec[i] != 0:
            lines.append(f"  | {i} => {_lean_rat(vec[i])}")
    lines.append("  | _ => zero")
    return "\n".join(lines)


def _lean_adj_def(name: str, graph: GraphSpec) -> str:
    lines = [f"def {name} (i j : Fin {graph.n}) : Bool :="]
    lines.append("  match i.val, j.val with")
    for u, v in graph.edges:
        lines.append(f"  | {u}, {v} => true")
        lines.append(f"  | {v}, {u} => true")
    lines.append("  | _, _ => false")
    return "\n".join(lines)


def emit_lovasz_dual_lean(
    module_name: str,
    graph: GraphSpec,
    lam: Fraction,
    dual_m: RatMatrix,
    lower: RatMatrix,
    diag: RatVector,
) -> str:
    """Emit a Pure-Init Lean 4.37.0 certificate proving ``alpha(G) <= lam``."""
    n = graph.n
    alpha_floor = int(lam.numerator // lam.denominator)
    parts = [
        "import FlagSpecCert",
        "",
        "open FlagSpecCert.RatQ",
        "open FlagSpecCert.FlagAlgebra",
        "open FlagSpecCert.LovaszTheta",
        "",
        f"namespace {module_name}",
        "",
        _lean_adj_def("certAdj", graph),
        "",
        _lean_mat_def("certDualM", n, dual_m),
        "",
        _lean_mat_def("certDualL", n, lower),
        "",
        _lean_vec_def("certDualD", n, diag),
        "",
        "theorem cert_dual_valid :",
        (
            f"    verifyLovaszDual {n} certAdj ({_lean_rat(lam)}) "
            "certDualM certDualL certDualD = true := by"
        ),
        "  decide",
        "",
        f"theorem cert_indep_upper_bound (S : Fin {n} → Bool) (hS : IsIndepSet {n} certAdj S) :",
        f"    indepCard {n} S ≤ {alpha_floor} :=",
        f"  dual_lovasz_certifies_nat_floor {n} certAdj ({_lean_rat(lam)}) {alpha_floor}",
        (
            "    certDualM certDualL certDualD cert_dual_valid "
            "(by unfold lt ofNat mkQ ofInt; decide) S hS"
        ),
        "",
        f"end {module_name}",
        "",
    ]
    return "\n".join(parts)


def emit_ramanujan_lift_lean(
    module_name: str,
    graph: GraphSpec,
    degree: int,
    negative_edges: set[tuple[int, int]],
    lower: RatMatrix,
    diag: RatVector,
) -> str:
    """Emit a Pure-Init Lean 4.37.0 certificate proving ``||A_s x||^2 <= 4(d-1)||x||^2``."""
    n = graph.n
    neg = {(min(u, v), max(u, v)) for u, v in negative_edges}
    sign_lines = [f"def certSign (i j : Fin {n}) : Bool :=", "  match i.val, j.val with"]
    for u, v in sorted(neg):
        sign_lines.append(f"  | {u}, {v} => true")
        sign_lines.append(f"  | {v}, {u} => true")
    sign_lines.append("  | _, _ => false")

    parts = [
        "import FlagSpecCert",
        "",
        "open FlagSpecCert.RatQ",
        "open FlagSpecCert.FlagAlgebra",
        "open FlagSpecCert.RamanujanLift",
        "",
        f"namespace {module_name}",
        "",
        _lean_adj_def("certAdj", graph),
        "",
        "\n".join(sign_lines),
        "",
        _lean_mat_def("certLiftL", n, lower),
        "",
        _lean_vec_def("certLiftD", n, diag),
        "",
        "theorem cert_lift_valid :",
        f"    verifyRamanujanLift {n} {degree} certAdj certSign certLiftL certLiftD = true := by",
        "  decide",
        "",
        f"theorem cert_ramanujan_bound (x : Fin {n} → RatQ) :",
        f"    le (normSq {n} (matVec {n} (signedAdjMat {n} certAdj certSign) x))",
        f"       (mul (ofNat {4 * (degree - 1)}) (normSq {n} x)) :=",
        (
            f"  ramanujan_psd_cert_bound {n} {degree} certAdj certSign "
            "certLiftL certLiftD cert_lift_valid x"
        ),
        "",
        f"end {module_name}",
        "",
    ]
    return "\n".join(parts)


def emit_cheeger_cut_lean(
    module_name: str,
    graph: GraphSpec,
    cut_vertices: set[int],
    tau: Fraction,
) -> str:
    """Emit a Pure-Init Lean 4.37.0 certificate verifying ``cheegerCutRhs <= tau^2``."""
    n = graph.n
    cut_lines = [f"def certCut (i : Fin {n}) : Bool :=", "  match i.val with"]
    for v in sorted(cut_vertices):
        cut_lines.append(f"  | {v} => true")
    cut_lines.append("  | _ => false")

    parts = [
        "import FlagSpecCert",
        "",
        "open FlagSpecCert.RatQ",
        "open FlagSpecCert.FlagAlgebra",
        "open FlagSpecCert.CheegerTau",
        "",
        f"namespace {module_name}",
        "",
        _lean_adj_def("certAdj", graph),
        "",
        "\n".join(cut_lines),
        "",
        "theorem cert_cheeger_valid :",
        f"    verifyCheegerCutBound {n} certAdj certCut ({_lean_rat(tau)}) = true := by",
        "  decide",
        "",
        f"end {module_name}",
        "",
    ]
    return "\n".join(parts)
