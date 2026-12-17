"""Zero-float exact rational LDL^T PSD verification & bounded-denom rationalization.

This module forms the shared trusted computing base (TCB) for Pillars FS1, FS3,
and FS4. Verification functions accept strictly ``fractions.Fraction`` matrices and
perform ZERO floating-point arithmetic. Any negative diagonal pivot (even ``-10^-9``),
asymmetry, or denominator-cap breach is rejected fail-closed with an explicit
counterexample vector ``x`` proving ``x^T M x < 0`` whenever ``M`` is indefinite.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from .ir import DEFAULT_MAX_DEN_BITS, check_denom_cap

RatMatrix = list[list[Fraction]]
RatVector = list[Fraction]


@dataclass(frozen=True)
class LdltResult:
    """Exact rational LDL^T factorization / verification receipt."""

    ok: bool
    reason: str
    lower: RatMatrix | None = None
    diag: RatVector | None = None
    failing_index: int | None = None
    failing_pivot: Fraction | None = None
    counterexample_vec: RatVector | None = None
    counterexample_quad: Fraction | None = None
    max_den_bits: int = 0


def to_rat_matrix(mat: Sequence[Sequence[Fraction | int]]) -> RatMatrix:
    """Convert an integer/Fraction 2D sequence into a fresh exact Fraction matrix."""
    out: RatMatrix = []
    for row in mat:
        r: list[Fraction] = []
        for entry in row:
            if isinstance(entry, float):
                raise TypeError("Floating-point values are forbidden in exact TCB matrices")
            r.append(Fraction(entry))
        out.append(r)
    return out


def is_square_exact(mat: RatMatrix) -> bool:
    n = len(mat)
    return all(len(row) == n for row in mat)


def find_asymmetry(mat: RatMatrix) -> tuple[int, int] | None:
    """Return the first ``(i, j)`` with ``mat[i][j] != mat[j][i]``, else ``None``."""
    n = len(mat)
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i]:
                return (i, j)
    return None


def mat_mul_exact(a: RatMatrix, b: RatMatrix) -> RatMatrix:
    """Exact rational matrix multiplication ``A @ B``."""
    n = len(a)
    m = len(b[0]) if b else 0
    k_dim = len(b)
    out: RatMatrix = [[Fraction(0)] * m for _ in range(n)]
    for i in range(n):
        for k in range(k_dim):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(m):
                out[i][j] += aik * b[k][j]
    return out


def mat_vec_exact(mat: RatMatrix, vec: RatVector) -> RatVector:
    """Exact rational matrix-vector product ``M x``."""
    return [sum((row[j] * vec[j] for j in range(len(vec))), Fraction(0)) for row in mat]


def quad_form_exact(mat: RatMatrix, vec: RatVector) -> Fraction:
    """Exact rational quadratic form ``x^T M x``."""
    mv = mat_vec_exact(mat, vec)
    return sum((vec[i] * mv[i] for i in range(len(vec))), Fraction(0))


def frob_inner_exact(a: RatMatrix, b: RatMatrix) -> Fraction:
    """Exact rational Frobenius inner product ``<A, B> = sum_{i,j} A_ij B_ij``."""
    n = len(a)
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            total += a[i][j] * b[i][j]
    return total


def ldlt_reconstruct_exact(lower: RatMatrix, diag: RatVector) -> RatMatrix:
    """Reconstruct ``L D L^T`` in exact rational arithmetic."""
    n = len(diag)
    out: RatMatrix = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s = Fraction(0)
            for k in range(min(i, j) + 1):
                if lower[i][k] != 0 and lower[j][k] != 0 and diag[k] != 0:
                    s += lower[i][k] * diag[k] * lower[j][k]
            out[i][j] = s
            out[j][i] = s
    return out


def _solve_unit_upper_transpose(lower: RatMatrix, rhs: RatVector, limit: int) -> RatVector:
    """Solve ``L^T x = rhs`` on prefix ``0..limit`` where ``L`` is unit lower-triangular."""
    n = len(lower)
    x = [Fraction(0)] * n
    for i in range(limit, -1, -1):
        s = rhs[i]
        for j in range(i + 1, limit + 1):
            s -= lower[j][i] * x[j]
        x[i] = s
    return x


def _max_matrix_den_bits(mat: RatMatrix) -> int:
    m = 1
    for row in mat:
        for val in row:
            bl = int(val.denominator).bit_length()
            if bl > m:
                m = bl
    return m


def _max_vec_den_bits(vec: RatVector) -> int:
    return max((int(v.denominator).bit_length() for v in vec), default=1)


def exact_ldlt_factor(
    mat: RatMatrix,
    *,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> LdltResult:
    """Compute exact ``Fraction`` ``L D L^T`` PSD factorization fail-closed.

    Handles exact PSD matrices with zero pivots (provided the remaining residual
    column below the zero pivot is identically zero). If a negative pivot ``D[j] < 0``
    or a nonzero residual off-diagonal under a zero pivot occurs, constructs an
    explicit exact rational vector ``x`` proving ``x^T M x < 0``.
    """
    n = len(mat)
    if not is_square_exact(mat):
        return LdltResult(ok=False, reason="non_square_matrix")
    asym = find_asymmetry(mat)
    if asym is not None:
        return LdltResult(
            ok=False,
            reason=f"asymmetric_matrix_at_{asym[0]}_{asym[1]}",
            failing_index=asym[0],
        )

    for i in range(n):
        for j in range(n):
            ok_cap, cap_msg = check_denom_cap(mat[i][j], max_den_bits=max_den_bits)
            if not ok_cap:
                return LdltResult(ok=False, reason=f"input_{cap_msg}", failing_index=i)

    lower: RatMatrix = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    diag: RatVector = [Fraction(0)] * n

    for j in range(n):
        s = mat[j][j]
        for k in range(j):
            s -= lower[j][k] * lower[j][k] * diag[k]

        if s < 0:
            # Construct explicit exact witness x solving L^T x = e_j so x^T M x = s < 0!
            rhs = [Fraction(1 if idx == j else 0) for idx in range(n)]
            x = _solve_unit_upper_transpose(lower, rhs, j)
            q_val = quad_form_exact(mat, x)
            return LdltResult(
                ok=False,
                reason="ldlt_negative_pivot",
                failing_index=j,
                failing_pivot=s,
                counterexample_vec=x,
                counterexample_quad=q_val,
            )

        diag[j] = s
        if s == 0:
            # For PSD, every remaining residual off-diagonal entry in column j MUST be 0!
            for i in range(j + 1, n):
                rem = mat[i][j]
                for k in range(j):
                    rem -= lower[i][k] * lower[j][k] * diag[k]
                if rem != 0:
                    # Residual 2x2 block [[0, rem], [rem, r_ii]] is strictly indefinite!
                    r_ii = mat[i][i]
                    for k in range(j):
                        r_ii -= lower[i][k] * lower[i][k] * diag[k]
                    # Choose y_j, y_i on the Schur block so 2*rem*y_j*y_i + r_ii*y_i^2 < 0:
                    # y_i = 1, y_j = -(abs(r_ii)+1)/(2*rem) => -(abs(r_ii)+1) + r_ii <= -1 < 0.
                    y_i = Fraction(1)
                    y_j = -(abs(r_ii) + Fraction(1)) / (Fraction(2) * rem)
                    # Solve L_prefix^T x = y_j e_j + y_i e_i (columns >= j are identity).
                    rhs = [Fraction(0)] * n
                    rhs[j] = y_j
                    rhs[i] = y_i
                    x = _solve_unit_upper_transpose(lower, rhs, i)
                    q_val = quad_form_exact(mat, x)
                    return LdltResult(
                        ok=False,
                        reason="ldlt_zero_pivot_nonzero_offdiag",
                        failing_index=j,
                        failing_pivot=Fraction(0),
                        counterexample_vec=x,
                        counterexample_quad=q_val,
                    )
                lower[i][j] = Fraction(0)
        else:
            for i in range(j + 1, n):
                rem = mat[i][j]
                for k in range(j):
                    rem -= lower[i][k] * lower[j][k] * diag[k]
                lower[i][j] = rem / s

    max_bits = max(_max_matrix_den_bits(lower), _max_vec_den_bits(diag))
    factor_cap = max_den_bits * 16
    if max_bits > factor_cap:
        return LdltResult(
            ok=False,
            reason=f"ldlt_factor_denom_bits_exceeded:{max_bits}",
            max_den_bits=max_bits,
        )

    return LdltResult(
        ok=True,
        reason="ok",
        lower=lower,
        diag=diag,
        max_den_bits=max_bits,
    )


def verify_ldlt_exact(
    mat: RatMatrix,
    lower: RatMatrix,
    diag: RatVector,
    *,
    max_den_bits: int = DEFAULT_MAX_DEN_BITS,
) -> LdltResult:
    """Verify an explicit rational ``(L, D)`` certificate against ``M`` with zero floats."""
    n = len(mat)
    if not is_square_exact(mat) or not is_square_exact(lower) or len(lower) != n or len(diag) != n:
        return LdltResult(ok=False, reason="dimension_mismatch")

    asym = find_asymmetry(mat)
    if asym is not None:
        return LdltResult(
            ok=False,
            reason=f"asymmetric_matrix_at_{asym[0]}_{asym[1]}",
            failing_index=asym[0],
        )

    for i in range(n):
        for j in range(n):
            ok_cap, cap_msg = check_denom_cap(mat[i][j], max_den_bits=max_den_bits)
            if not ok_cap:
                return LdltResult(ok=False, reason=f"input_{cap_msg}", failing_index=i)

    factor_cap = max_den_bits * 16
    for k in range(n):
        ok_cap, cap_msg = check_denom_cap(diag[k], max_den_bits=factor_cap)
        if not ok_cap:
            return LdltResult(ok=False, reason=f"diag_{cap_msg}", failing_index=k)
        if diag[k] < 0:
            # Try to evaluate negative witness via L^T x = e_k if L is unit lower triangular
            x = _solve_unit_upper_transpose(
                lower,
                [Fraction(1 if idx == k else 0) for idx in range(n)],
                k,
            )
            q_val = quad_form_exact(mat, x)
            return LdltResult(
                ok=False,
                reason="ldlt_negative_pivot",
                failing_index=k,
                failing_pivot=diag[k],
                counterexample_vec=x,
                counterexample_quad=q_val,
            )

    for i in range(n):
        for j in range(n):
            ok_cap, cap_msg = check_denom_cap(lower[i][j], max_den_bits=factor_cap)
            if not ok_cap:
                return LdltResult(ok=False, reason=f"lower_{cap_msg}", failing_index=i)

    recon = ldlt_reconstruct_exact(lower, diag)
    for i in range(n):
        for j in range(n):
            if recon[i][j] != mat[i][j]:
                return LdltResult(
                    ok=False,
                    reason=f"ldlt_reconstruction_mismatch_at_{i}_{j}",
                    failing_index=i,
                )

    max_bits = max(_max_matrix_den_bits(lower), _max_vec_den_bits(diag))
    return LdltResult(ok=True, reason="ok", lower=lower, diag=diag, max_den_bits=max_bits)


def rationalize_symmetric_matrix(
    float_mat: Sequence[Sequence[float]],
    *,
    max_den: int = 10_000,
) -> RatMatrix:
    """Untrusted discovery bridge: map float64 matrix to bounded-denom symmetric Fraction matrix."""
    n = len(float_mat)
    out: RatMatrix = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        out[i][i] = Fraction(float(float_mat[i][i])).limit_denominator(max_den)
        for j in range(i + 1, n):
            avg = 0.5 * (float(float_mat[i][j]) + float(float_mat[j][i]))
            q = Fraction(avg).limit_denominator(max_den)
            out[i][j] = q
            out[j][i] = q
    return out
