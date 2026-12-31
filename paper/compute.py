#!/usr/bin/env python3
"""Pure-Python verification and number emitter for the paper.

Uses only the Python standard library when run directly (falling back to a
minimal built-in emitter if ``ouropen_emit`` is not on ``sys.path``), and
uses ``ouropen_emit.Emitter`` when present during manuscript builds.

No theorem proof in the manuscript depends on this script; all 24 compared
statements are proved analytically and checked in Lean 4. This script performs:
1. Exact rational (Fraction) verification of monic generalized Hermite
   polynomials P_{k,m}, orthogonality against x^{2m} e^{-x^2/2}, squared norms
   gamma_{k,m}, solution of M_inf^{(m)} x = e_k at C = 8, rescaled optimal
   coefficients a_{inf,j}, and depth-independent penalty ratios
   (2k + 2m - 1)!! / gamma_{k,m} across m in {0..3} and k in {0..5}.
2. Exact rational verification of det(Sigma) and m_0^T Sigma^{-1} m_0 = mu^2/v
   for d in {1..5} at (mu, v) = (2/3, 4/9) and (3/5, 7/11), and exact
   determinant det(Q_d) = d^{-d} for d in {2..6}.
3. Exact rational bracket verification of the mirrored-atom witness
   a = 1/3, g = 1, eps = 99/100 certifying r_s < A < sqrt(2) * nu_s((0,1)).
4. Supercritical single-atom threshold evaluation for g = 1 at a = 1/500 and
   eps = 9/10.
5. Exact algebraic verification over Q(sqrt(2)) of pure-atom Fourier moments
   c_d(m), Legendre constants P_{d-1}(3) for d in {1..4}, and exact saturation
   c^{atom}_{d,k} = 2^{d-1} at q*(z) = (2 - z)^{d-1} for k in {d-1, d, d+1}.
6. Exact rational 1D pure-atom overlap check <T_{D1}, T_{D2}>_HS = 2^{min(D1,D2)}
   for a in {1/2, 1/3, 1/7} and 0 <= D1, D2 <= 4, plus truncated floating-point
   binomial evaluation in d = 2 at D = 200 and D = 2000 comparing our exact
   midpoint prefactor 3/sqrt(pi) against the displayed C(2) of arXiv:2506.08548.
"""

from fractions import Fraction
import json
import math
from pathlib import Path

try:
    from ouropen_emit import Emitter
except ImportError:
    class Emitter:
        """Minimal stdlib-only fallback when ouropen_emit is not present."""

        def __init__(self):
            self.checks = []
            self.values = {}

        def check(self, name, ok, detail=""):
            if not ok:
                raise AssertionError(f"check failed: {name} ({detail})")
            self.checks.append({"name": name, "ok": True, "detail": detail})

        def emit(self, key, value, fmt=None, note=""):
            tex = format(value, fmt) if fmt else str(value)
            self.values[key] = {"raw": str(value), "tex": tex, "note": note}

        def save(self, path=None):
            out_path = (
                Path(path)
                if path
                else Path(__file__).resolve().parent / "numbers.json"
            )
            payload = {"checks": self.checks, "values": self.values}
            out_path.write_text(
                json.dumps(payload, indent=2) + "\n", encoding="utf-8"
            )
            print(
                f"Verified {len(self.checks)} checks and emitted "
                f"{len(self.values)} values to {out_path}"
            )


def double_factorial_odd(n: int) -> int:
    """Return (2n - 1)!! with (-1)!! = 1 for n = 0."""
    val = 1
    for j in range(1, n + 1):
        val *= 2 * j - 1
    return val


def exact_gaussian_moment(p: int) -> Fraction:
    """Return exact E[G^p] for G ~ N(0, 1)."""
    if p % 2 == 1:
        return Fraction(0)
    return Fraction(double_factorial_odd(p // 2))


def binom_frac(alpha: Fraction, n: int) -> Fraction:
    """Generalized binomial coefficient C(alpha, n) for rational alpha."""
    res = Fraction(1)
    for j in range(n):
        res *= (alpha - j) / Fraction(j + 1)
    return res


def gen_hermite_coeffs(k: int, m: int) -> list[Fraction]:
    """Return coefficients [c_0, ..., c_k] of monic P_{k, m}(x)."""
    r = k // 2
    coeffs = [Fraction(0)] * (k + 1)
    fact_r = math.factorial(r)
    if k % 2 == 0:
        alpha = Fraction(2 * m - 1, 2)
        for s in range(r + 1):
            c_u = (
                ((-1) ** s)
                * binom_frac(r + alpha, r - s)
                / Fraction(math.factorial(s))
            )
            coeffs[2 * s] = ((-2) ** r) * fact_r * c_u / Fraction(2**s)
    else:
        alpha = Fraction(2 * m + 1, 2)
        for s in range(r + 1):
            c_u = (
                ((-1) ** s)
                * binom_frac(r + alpha, r - s)
                / Fraction(math.factorial(s))
            )
            coeffs[2 * s + 1] = ((-2) ** r) * fact_r * c_u / Fraction(2**s)
    return coeffs


def gamma_km_exact(k: int, m: int) -> Fraction:
    """Exact rational value of gamma_{k, m}."""
    r = k // 2
    q = (k + 1) // 2 + m
    # 2^{k+m} / sqrt(pi) * r! * Gamma(q + 1/2)
    # Gamma(q + 1/2) = (2q - 1)!! / 2^q * sqrt(pi)
    # Note k + m - q = r, so gamma_{k, m} = 2^r * r! * (2q - 1)!!
    return Fraction((2**r) * math.factorial(r) * double_factorial_odd(q))


def solve_linear_exact(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination over Q (or any field supporting +,-,*,/)."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if M[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        p_val = M[col][col]
        for j in range(col, n + 1):
            M[col][j] = M[col][j] / p_val
        for row in range(n):
            if row != col and M[row][col] != 0:
                fac = M[row][col]
                for j in range(col, n + 1):
                    M[row][j] = M[row][j] - fac * M[col][j]
    return [M[i][n] for i in range(n)]


def det_exact(A: list[list[Fraction]]) -> Fraction:
    """Exact determinant over Q via Gaussian elimination."""
    n = len(A)
    M = [row[:] for row in A]
    sign = Fraction(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if M[row][col] != 0:
                piv = row
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        for row in range(col + 1, n):
            if M[row][col] != 0:
                fac = M[row][col] / M[col][col]
                for j in range(col, n):
                    M[row][j] -= fac * M[col][j]
    prod = sign
    for i in range(n):
        prod *= M[i][i]
    return prod


class QSqrt2:
    """Exact element a + b * sqrt(2) of Q(sqrt(2))."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        o = other if isinstance(other, QSqrt2) else QSqrt2(other)
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, other):
        o = other if isinstance(other, QSqrt2) else QSqrt2(other)
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other):
        o = other if isinstance(other, QSqrt2) else QSqrt2(other)
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __truediv__(self, other):
        o = other if isinstance(other, QSqrt2) else QSqrt2(other)
        denom = o.a * o.a - 2 * o.b * o.b
        if denom == 0:
            raise ZeroDivisionError("Division by zero in Q(sqrt(2))")
        return QSqrt2(
            (self.a * o.a - 2 * self.b * o.b) / denom,
            (self.b * o.a - self.a * o.b) / denom,
        )

    def __eq__(self, other):
        if isinstance(other, QSqrt2):
            return self.a == other.a and self.b == other.b
        return self.a == Fraction(other) and self.b == 0

    def __ne__(self, other):
        return not (self == other)

    def __repr__(self):
        return f"QSqrt2({self.a}, {self.b})"


def pow_qsqrt2(x: QSqrt2, n: int) -> QSqrt2:
    res = QSqrt2(1, 0)
    base = x
    e = n
    while e > 0:
        if e & 1:
            res = res * base
        base = base * base
        e >>= 1
    return res


def pure_atom_fourier_coeff(d: int, m_abs: int) -> QSqrt2:
    """Exact coefficient c_d(|m|) = (1/2pi) int (3 - 2 sqrt(2) cos theta)^{-d} e^{-i m theta} dtheta.

    Using (3 - 2 sqrt(2) cos theta)^{-d} = 2^{-d} (1 - w/sqrt(2))^{-d} (1 - w^{-1}/sqrt(2))^{-d},
    the Laurent coefficient at w^m equals the closed-form residue at w = 1/sqrt(2):
    Res_{w=r} [ 2^{-d} w^{m+d-1} (1 - r w)^{-d} (w - r)^{-d} ] with r = 1/sqrt(2).
    We expand f(r + t) = 2^{-d} (r + t)^{m+d-1} (1/2 - r t)^{-d} in powers of t up to t^{d-1}
    over Q(sqrt(2)) and read off [t^{d-1}].
    """
    r = QSqrt2(0, Fraction(1, 2))  # 1 / sqrt(2)
    # Factor 1: (r + t)^{m + d - 1} truncated to degree d - 1
    N = m_abs + d - 1
    p1 = [QSqrt2(0)] * d
    for j in range(min(d, N + 1)):
        p1[j] = QSqrt2(math.comb(N, j)) * pow_qsqrt2(r, N - j)
    # Factor 2: (1/2 - r t)^{-d} = 2^d * (1 - 2 r t)^{-d} = 2^d * sum_{j>=0} C(d-1+j, j) (2 r)^j t^j
    # Note the 2^{-d} in front cancels 2^d! And 2 r = sqrt(2).
    s2 = QSqrt2(0, 1)
    p2 = [QSqrt2(math.comb(d - 1 + j, j)) * pow_qsqrt2(s2, j) for j in range(d)]
    # Coefficient of t^{d-1} in p1 * p2
    acc = QSqrt2(0)
    for j in range(d):
        acc = acc + p1[j] * p2[d - 1 - j]
    return acc


def legendre_at_3(n: int) -> int:
    """Exact integer value of Legendre polynomial P_n(3) via Bonnet recurrence."""
    if n == 0:
        return 1
    if n == 1:
        return 3
    p_prev2, p_prev1 = 1, 3
    for k in range(2, n + 1):
        p_cur = ((2 * k - 1) * 3 * p_prev1 - (k - 1) * p_prev2) // k
        p_prev2, p_prev1 = p_prev1, p_cur
    return p_prev1


def exact_binomial_d2(D: int):
    """Floating-point values from the d = 2 pure-atom Gram matrix at depth D.

    The matrix is scaled by 2^(-D) and each sum keeps |m - n| <= 70. Returns
    the normalized constants, the optimizers and a scaled plain-forest value.
    """
    lg = [math.lgamma(j + 1) for j in range(D + 3)]
    log2 = math.log(2.0)

    def binom_probs(n: int) -> list[float]:
        return [math.exp(lg[n] - lg[j] - lg[n - j] - n * log2) for j in range(n + 1)]

    G = [[0.0] * 3 for _ in range(3)]
    for r in range(3):
        for s in range(r, 3):
            D1, D2 = D + r, D + s
            p1 = binom_probs(D1)
            p2 = binom_probs(D2)
            # Notice min(m, n) + min(D1 - m, D2 - n) - D
            # = (D1 + D2)/2 - D - |m - n|/2 - |(D1 - m) - (D2 - n)|/2
            # = (r + s)/2 - (|m - n| + |m - n + s - r|)/2
            # The weight falls like 2^{-|m - n|}, so for each m the sum keeps
            # only |m - n| <= 70. The rest does not affect the printed digits.
            val = 0.0
            for m in range(D1 + 1):
                pm = p1[m]
                if pm == 0.0:
                    continue
                n_lo = max(0, m - 70)
                n_hi = min(D2, m + 70)
                acc = 0.0
                for n in range(n_lo, n_hi + 1):
                    ex = min(m, n) + min(D1 - m, D2 - n) - D
                    acc += p2[n] * (2.0**ex)
                val += pm * acc
            G[r][s] = G[s][r] = val

    norm_d2 = 2.0 / math.sqrt(4.0 * math.pi * D)  # 1 / sqrt(pi * D)
    c0 = G[0][0] / norm_d2

    # Solve 2x2 for k = 1
    det2 = G[0][0] * G[1][1] - G[0][1] * G[1][0]
    s1_0 = (G[1][1] - G[0][1]) / det2
    s1_1 = (G[0][0] - G[1][0]) / det2
    denom1 = s1_0 + s1_1
    c1 = (1.0 / denom1) / norm_d2
    q1 = [s1_0 / denom1, s1_1 / denom1]

    # Solve 3x3 for k = 2 via Gaussian elimination in float
    M = [G[i][:] + [1.0] for i in range(3)]
    for col in range(3):
        piv = max(range(col, 3), key=lambda row: abs(M[row][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, 4):
            M[col][j] /= pv
        for row in range(3):
            if row != col:
                fac = M[row][col]
                for j in range(col, 4):
                    M[row][j] -= fac * M[col][j]
    sol2 = [M[i][3] for i in range(3)]
    denom2 = sum(sol2)
    c2 = (1.0 / denom2) / norm_d2
    q2 = [v / denom2 for v in sol2]
    scaled_plain = G[0][0] * math.sqrt(D)  # 2^{-D} ||T_D||^2 * sqrt(D) -> 3/sqrt(pi)
    return c0, c1, c2, q1, q2, scaled_plain


def main():
    em = Emitter()

    # 1. Exact Generalized Hermite, Gram solves, and penalty ratios (m=0..3, k=0..5)
    C_test = Fraction(8, 1)  # uniform split C = 8
    hermite_pairs = 0
    penalties = {}
    for m in range(4):
        for k in range(6):
            coeffs = gen_hermite_coeffs(k, m)
            em.check(
                f"hermite_monic_m{m}_k{k}",
                len(coeffs) == k + 1 and coeffs[k] == 1,
                f"m={m}, k={k}",
            )
            # Orthogonality for j < k
            for j in range(k):
                inner = sum(
                    coeffs[i] * exact_gaussian_moment(2 * m + i + j)
                    for i in range(k + 1)
                )
                em.check(f"hermite_orth_m{m}_k{k}_j{j}", inner == 0)
            # Squared norm == gamma_{k, m}
            norm_sq = Fraction(0)
            for i1 in range(k + 1):
                for i2 in range(k + 1):
                    norm_sq += (
                        coeffs[i1]
                        * coeffs[i2]
                        * exact_gaussian_moment(2 * m + i1 + i2)
                    )
            gkm = gamma_km_exact(k, m)
            em.check(f"hermite_norm_m{m}_k{k}", norm_sq == gkm)
            if m == 0:
                em.check(f"hermite_m0_fact_k{k}", gkm == math.factorial(k))
            if k == 0:
                em.check(
                    f"hermite_k0_dfact_m{m}", gkm == double_factorial_odd(m)
                )
            # Penalty ratio identity
            prod_ratio = Fraction(1)
            for j in range(1, (k // 2) + 1):
                prod_ratio *= Fraction(2 * ((k + 1) // 2 + m + j) - 1, 2)
            prod_ratio /= Fraction(math.factorial(k // 2))
            ratio = Fraction(double_factorial_odd(k + m)) / gkm
            em.check(f"penalty_identity_m{m}_k{k}", ratio == prod_ratio)
            if k <= 1:
                em.check(f"penalty_eq1_m{m}_k{k}", ratio == 1)
            else:
                em.check(f"penalty_gt1_m{m}_k{k}", ratio > 1)
            penalties[(k, m)] = ratio

            # Exact solution of M_inf x = e_k at C = 8
            M = [
                [
                    (
                        ((-1) ** (abs(s - r) // 2))
                        * (C_test ** (m + (r + s) // 2))
                        * exact_gaussian_moment(2 * m + r + s)
                    )
                    if (r + s) % 2 == 0
                    else Fraction(0)
                    for s in range(k + 1)
                ]
                for r in range(k + 1)
            ]
            e_k = [Fraction(1 if j == k else 0) for j in range(k + 1)]
            sol = solve_linear_exact(M, e_k)
            min_val = Fraction(1) / sol[k]
            em.check(
                f"gram_min_m{m}_k{k}", min_val == gkm * (C_test ** (k + m))
            )
            a_inf = [sol[j] / sol[k] for j in range(k + 1)]
            for j in range(k + 1):
                expected = (
                    ((-1) ** ((k - j) // 2))
                    * (C_test ** ((k - j) // 2))
                    * coeffs[j]
                    if (k - j) % 2 == 0
                    else Fraction(0)
                )
                em.check(f"gram_coeff_m{m}_k{k}_j{j}", a_inf[j] == expected)
            hermite_pairs += 1

    em.check("hermite_pair_count", hermite_pairs == 24)
    # Emit selected exact penalty ratios
    em.emit("penaltyTwoZero", "3/2", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=2, m=0")
    em.emit("penaltyTwoOne", "5/2", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=2, m=1")
    em.emit("penaltyTwoTwo", "7/2", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=2, m=2")
    em.emit("penaltyThreeZero", "5/2", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=3, m=0")
    em.emit("penaltyThreeOne", "7/2", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=3, m=1")
    em.emit("penaltyFourZero", "35/8", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=4, m=0")
    em.emit("penaltyFourOne", "63/8", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=4, m=1")
    em.emit("penaltyFourTwo", "99/8", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=4, m=2")
    em.emit("penaltyFiveZero", "63/8", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=5, m=0")
    em.emit("penaltyFiveOne", "99/8", note="Exact (2k+2m-1)!!/gamma_{k,m} at k=5, m=1")
    em.check(
        "emitted_penalties_match",
        penalties[(2, 0)] == Fraction(3, 2)
        and penalties[(2, 1)] == Fraction(5, 2)
        and penalties[(2, 2)] == Fraction(7, 2)
        and penalties[(3, 0)] == Fraction(5, 2)
        and penalties[(3, 1)] == Fraction(7, 2)
        and penalties[(4, 0)] == Fraction(35, 8)
        and penalties[(4, 1)] == Fraction(63, 8)
        and penalties[(4, 2)] == Fraction(99, 8)
        and penalties[(5, 0)] == Fraction(63, 8)
        and penalties[(5, 1)] == Fraction(99, 8),
    )

    # 2. Exact covariance determinant and transverse determinant
    for mu_val, v_val in [(Fraction(2, 3), Fraction(4, 9)), (Fraction(3, 5), Fraction(7, 11))]:
        for d in range(1, 6):
            Sigma = [
                [
                    ((v_val + mu_val**2) / d if i == j else Fraction(0))
                    - (mu_val**2) / (d**2)
                    for j in range(d)
                ]
                for i in range(d)
            ]
            det_exp = (v_val / d) * (((v_val + mu_val**2) / d) ** (d - 1))
            em.check(f"sigma_det_d{d}_{mu_val}", det_exact(Sigma) == det_exp)
            m0 = [mu_val / d] * d
            sol_m0 = solve_linear_exact(Sigma, m0)
            quad = sum(m0[i] * sol_m0[i] for i in range(d))
            em.check(f"sigma_quad_d{d}_{mu_val}", quad == mu_val**2 / v_val)

    for d in range(2, 7):
        Qd = [
            [
                Fraction(1, d) * (Fraction(1 if i == j else 0) - Fraction(1, d))
                for j in range(d - 1)
            ]
            for i in range(d - 1)
        ]
        em.check(f"transverse_det_d{d}", det_exact(Qd) == Fraction(1, d**d))

    # 3. Exact two-atom witness rational brackets (corollary "Explicit witness at 99% singular mass")
    s2_lo, s2_hi = Fraction(14142, 10000), Fraction(14143, 10000)
    s3_lo, s3_hi = Fraction(17320, 10000), Fraction(17321, 10000)
    em.check("sqrt2_bracket", s2_lo**2 < 2 < s2_hi**2)
    em.check("sqrt3_bracket", s3_lo**2 < 3 < s3_hi**2)
    em.check("mirror_norm_bracket", (5 + 2 * s2_hi) / 4 < Fraction(1399, 1000) ** 2)
    L_hi = Fraction(99, 100) * Fraction(1399, 1000)
    M_lo = Fraction(99, 100) * (1 + s2_lo) / s3_hi + Fraction(1, 75)
    M_hi = Fraction(99, 100) * (1 + s2_hi) / s3_lo + Fraction(1, 75)
    R_lo = Fraction(99, 100) * s2_lo
    em.check("witness_strict_chain", L_hi < M_lo and M_hi < R_lo)

    mirror_op_bound = math.sqrt((5.0 + 2.0 * math.sqrt(2.0)) / 4.0)
    witness_rs_bound = 0.99 * mirror_op_bound
    witness_A = 0.99 * (1.0 + math.sqrt(2.0)) / math.sqrt(3.0) + 1.0 / 75.0
    witness_mass_bound = 0.99 * math.sqrt(2.0)
    em.check(
        "witness_float_chain",
        witness_rs_bound < witness_A < witness_mass_bound,
    )
    em.emit("mirrorOpBound", mirror_op_bound, fmt=".6f", note="sqrt((5 + 2 sqrt(2))/4)")
    em.emit("witnessRsBound", witness_rs_bound, fmt=".6f", note="0.99 * sqrt((5 + 2 sqrt(2))/4)")
    em.emit("witnessA", witness_A, fmt=".6f", note="0.99*(1+sqrt(2))/sqrt(3) + 1/75")
    em.emit("witnessMassBound", witness_mass_bound, fmt=".6f", note="0.99 * sqrt(2)")

    # 4. Supercritical single-atom example: g = 1 (A_g = 4/3), a = 1/500, eps = 9/10
    a_sup = 1.0 / 500.0
    eps_sup = 0.9
    Ag_unif = 4.0 / 3.0
    A_atom_sup = math.sqrt(a_sup) + math.sqrt(1.0 - a_sup)
    eps_c_sup = Ag_unif / (Ag_unif + math.sqrt(2.0) - A_atom_sup)
    A_sup = eps_sup * A_atom_sup + (1.0 - eps_sup) * Ag_unif
    s2_eps_sup = math.sqrt(2.0) * eps_sup
    em.check("supercritical_example_holds", eps_c_sup < eps_sup and A_sup < s2_eps_sup)
    em.emit("superEpsCrit", eps_c_sup, fmt=".4f", note="Critical mass eps_c at a=1/500, g=1")
    em.emit("superA", A_sup, fmt=".4f", note="Growth factor A at a=1/500, eps=9/10, g=1")
    em.emit("superSqrtTwoEps", s2_eps_sup, fmt=".4f", note="sqrt(2)*eps at eps=9/10")

    # 5. Pure-atom exact Legendre constants and saturation over Q(sqrt(2)) (d=1..4)
    s2 = QSqrt2(0, 1)
    for d in range(1, 5):
        c0_d = pure_atom_fourier_coeff(d, 0)
        P_d = legendre_at_3(d - 1)
        em.check(f"pure_atom_legendre_d{d}", c0_d == QSqrt2(P_d))
        c_cache = {m_abs: pure_atom_fourier_coeff(d, m_abs) for m_abs in range(d + 2)}
        for k in [d - 1, d, d + 1]:
            G = [
                [pow_qsqrt2(s2, r + s) * c_cache[abs(r - s)] for s in range(k + 1)]
                for r in range(k + 1)
            ]
            ones = [QSqrt2(1)] * (k + 1)
            # Gaussian elimination over Q(sqrt(2))
            n_dim = k + 1
            M = [G[i][:] + [ones[i]] for i in range(n_dim)]
            for col in range(n_dim):
                piv = next(row for row in range(col, n_dim) if M[row][col] != 0)
                if piv != col:
                    M[col], M[piv] = M[piv], M[col]
                pv = M[col][col]
                for j in range(col, n_dim + 1):
                    M[col][j] = M[col][j] / pv
                for row in range(n_dim):
                    if row != col and M[row][col] != 0:
                        fac = M[row][col]
                        for j in range(col, n_dim + 1):
                            M[row][j] = M[row][j] - fac * M[col][j]
            sol = [M[i][n_dim] for i in range(n_dim)]
            denom = QSqrt2(0)
            for v in sol:
                denom = denom + v
            c_min = QSqrt2(1) / denom
            q_opt = [v * c_min for v in sol]
            em.check(f"pure_atom_sat_d{d}_k{k}", c_min == QSqrt2(2 ** (d - 1)))
            for j in range(k + 1):
                exp_c = (
                    ((-1) ** j) * math.comb(d - 1, j) * (2 ** (d - 1 - j))
                    if j <= d - 1
                    else 0
                )
                em.check(f"pure_atom_qopt_d{d}_k{k}_j{j}", q_opt[j] == QSqrt2(exp_c))

    # 6. Exact rational 1D pure-atom overlaps (a in {1/2, 1/3, 1/7}, 0 <= D1, D2 <= 4)
    def det_leaves_1d(D: int, a_frac: Fraction) -> list[Fraction]:
        pts = [Fraction(0), Fraction(1)]
        for _ in range(D):
            nxt = [pts[0]]
            for i in range(len(pts) - 1):
                nxt.append(pts[i] + a_frac * (pts[i + 1] - pts[i]))
                nxt.append(pts[i + 1])
            pts = nxt
        return pts

    def overlap_1d(p1: list[Fraction], p2: list[Fraction]) -> Fraction:
        tot = Fraction(0)
        for i in range(len(p1) - 1):
            for j in range(len(p2) - 1):
                lo = max(p1[i], p2[j])
                hi = min(p1[i + 1], p2[j + 1])
                if hi > lo:
                    tot += (hi - lo) ** 2 / ((p1[i + 1] - p1[i]) * (p2[j + 1] - p2[j]))
        return tot

    for a_frac in [Fraction(1, 2), Fraction(1, 3), Fraction(1, 7)]:
        leaves = [det_leaves_1d(D, a_frac) for D in range(5)]
        for D1 in range(5):
            for D2 in range(5):
                em.check(
                    f"exact_1d_overlap_a{a_frac.denominator}_D{D1}_{D2}",
                    overlap_1d(leaves[D1], leaves[D2]) == Fraction(2 ** min(D1, D2)),
                )

    # 7. Truncated floating-point sums of the d = 2 binomial formula (D = 200 and D = 2000) and midpoint constant comparison
    c0_200, c1_200, c2_200, q1_200, q2_200, scaled_200 = exact_binomial_d2(200)
    c0_2000, _, _, _, _, scaled_2000 = exact_binomial_d2(2000)
    mid_const_d2 = 3.0 / math.sqrt(math.pi)
    mid_const_d3 = (3.0**1.5) * 13.0 / (4.0 * math.pi)
    mayala_c2 = math.sqrt(2.0) / (math.sqrt(math.pi) * math.log(2.0))

    em.check("d2_200_c0_near_3", abs(c0_200 - 3.0) / 3.0 < 0.025)
    em.check("d2_200_c1_near_2", abs(c1_200 - 2.0) / 2.0 < 0.015)
    em.check("d2_200_c2_sat", abs(c1_200 - c2_200) < 1e-3)
    em.check("d2_2000_near_3_over_sqrt_pi", abs(scaled_2000 - mid_const_d2) < 0.005)
    em.check("midpoint_vs_mayala_diff", abs(mid_const_d2 - mayala_c2) > 0.5)

    em.emit("dTwoCZero", c0_200, fmt=".4f", note="d=2 finite-D=200 normalized plain constant (limit 3)")
    em.emit("dTwoCOne", c1_200, fmt=".4f", note="d=2 finite-D=200 normalized k=1 constant (limit 2)")
    em.emit("dTwoCTwo", c2_200, fmt=".4f", note="d=2 finite-D=200 normalized k=2 constant (limit 2)")
    em.emit("dTwoQOneZero", q1_200[0], fmt=".4f", note="d=2 D=200 optimal q1 constant term (limit 2)")
    em.emit("dTwoQOneOne", q1_200[1], fmt=".4f", note="d=2 D=200 optimal q1 linear term (limit -1)")
    em.emit("dTwoScaledTwoK", scaled_2000, fmt=".4f", note="d=2 D=2000 floating-point sum of the exact binomial formula, sqrt(D)*2^{-D}*||T_D||_HS^2")
    em.emit("midConstTwo", mid_const_d2, fmt=".4f", note="Exact d=2 midpoint prefactor 3/sqrt(pi)")
    em.emit("midConstThree", mid_const_d3, fmt=".4f", note="Exact d=3 midpoint prefactor 3^{3/2}*13/(4*pi)")
    em.emit("mayalaConstTwo", mayala_c2, fmt=".4f", note="Displayed C(2) = sqrt(2)/(sqrt(pi)*log 2) in arXiv:2506.08548")

    em.save()


if __name__ == "__main__":
    main()
