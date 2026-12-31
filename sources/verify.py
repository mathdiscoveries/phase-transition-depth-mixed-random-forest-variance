#!/usr/bin/env python3
"""
Standalone verification script for Theorems 1-3:
  1. Exact symbolic/rational checks (SymPy & Fractions):
     - Generalized Hermite polynomials P_{k,m}, orthogonality, gamma_{k,m},
       limiting Gram matrix M_inf^{(m)}, optimal rescaled coefficients a_{inf,j},
       and universal depth-independent penalty ratio (2k+2m-1)!! / gamma_{k,m}
       across m = 0..3 and k = 0..5.
     - Covariance matrix Sigma, determinant, and m_0^T Sigma^{-1} m_0 for d=1..5.
     - Transverse quadratic form Q_d determinant det(Q_d) = d^{-d} for d=2..6.
     - Two-atom witness inequalities (a=1/3, g=1, eps=99/100) via exact rational
       brackets and exact SymPy comparison.
     - Pure-atom Legendre-polynomial constants P_{d-1}(3) and exact Hardy-space
       saturation c^{atom}_{d,k} = 2^{d-1} at q*(z) = (2-z)^{d-1} for d=1..4.
  2. Numerical diagnostics for Theorem 1(2) & 1(3):
     - Scalar dominant-eigenvalue quadrature diagnostics (omitting ||rho_xi||_2^2
       and the matching limiting density norm ||rho||_2^{2d}) for the Generalized
       Hermite factor gamma_{k,m} C^{k+m} and rescaled coefficients a_{inf,j}:
       uniform splits in d=1 (m=0,1,2; k=0..3) and Beta(2,5) in d=2 (m=1; k=0..2).
     - Piecewise-constant Galerkin compression norm diagnostic (N=200) for
       ||U_0[(delta_(1/3)+delta_(2/3))/2]|| against the proved upper bound
       sqrt((5 + 2*sqrt(2))/4) < sqrt(2) (no normalized iterates computed).
  3. Finite-depth Monte Carlo diagnostic for Theorem 2 (d=1 supercritical mixture):
     - Exact-rational-endpoint (common denominator (125 * 2^53)^(D+1), exact
       zero-remainder integer splits guaranteeing strictly positive widths for
       every draw) 1D tree-pair Monte Carlo at D in {2, 4, 6, 8} illustrating
       finite-depth estimates of ||T_D||^2/(2*eps^2)^D > 1 and
       V_{D,1}(1)/V_{D,0}(1) > 0.90 (does not test Wold or Wiener convergence).
  4. Finite-D diagnostics for Theorem 3 (pure-atom splits nu = delta_a),
     distinct from Section 1 exact symbolic algebra:
     - Exact rational 1D overlap check <T_{D1}, T_{D2}>_HS = 2^{min(D1,D2)}
       for a in {1/2, 1/3, 1/7} and 0 <= D1, D2 <= 4.
     - Floating-point finite-D diagnostic in d=2 (D=200) and finite Fourier-grid
       (M=128) floating-point diagnostic in d=3 (D=80, k=0,2,3) illustrating
       approach to P_{d-1}(3), saturation at 2^{d-1} for k >= d-1, and
       q*_{D,k}(z) -> (2-z)^{d-1}.
"""

import math
import time
from fractions import Fraction
import numpy as np
import sympy as sp


def double_factorial_odd(n: int) -> int:
    """Return (2n-1)!! with convention (-1)!! = 1 for n = 0."""
    val = 1
    for j in range(1, n + 1):
        val *= 2 * j - 1
    return val


def exact_gaussian_moment(p: int) -> sp.Rational:
    """Return exact E[G^p] for G ~ N(0, 1)."""
    if p % 2 == 1:
        return sp.Rational(0)
    return sp.Rational(double_factorial_odd(p // 2))


def laguerre_poly(r: int, alpha: sp.Rational, u: sp.Symbol) -> sp.Expr:
    """Generalized Laguerre polynomial L_r^{(alpha)}(u)."""
    res = sp.Integer(0)
    for s in range(r + 1):
        res += (-1) ** s * sp.binomial(r + alpha, r - s) * u**s / sp.factorial(s)
    return sp.expand(res)


def generalized_hermite_poly(k: int, m: int, x: sp.Symbol) -> sp.Expr:
    """Monic generalized Hermite polynomial P_{k, m}(x) for weight x^{2m} e^{-x^2/2}."""
    r = k // 2
    if k % 2 == 0:
        return sp.expand((-2) ** r * sp.factorial(r) * laguerre_poly(r, sp.Rational(2 * m - 1, 2), x**2 / 2))
    else:
        return sp.expand((-2) ** r * sp.factorial(r) * x * laguerre_poly(r, sp.Rational(2 * m + 1, 2), x**2 / 2))


def section1_exact_symbolic():
    print("=== Section 1: Exact Symbolic & Rational Checks ===")
    x = sp.Symbol("x")
    C_sym = sp.Symbol("C", positive=True)

    # 1A. Generalized Hermite polynomials, orthogonality, gamma_{k,m}, M_inf^{(m)}, penalty ratio
    for m in range(4):
        for k in range(6):
            P = generalized_hermite_poly(k, m, x)
            poly_P = sp.Poly(P, x)
            assert poly_P.degree() == k and poly_P.LC() == 1, f"Not monic deg k: {m}, {k}"

            # Check orthogonality E[G^{2m} P_{k,m}(G) G^j] == 0 for j < k
            coeffs_P = poly_P.all_coeffs()[::-1]  # coeffs_P[i] = [x^i] P
            for j in range(k):
                inner = sum(coeffs_P[i] * exact_gaussian_moment(2 * m + i + j) for i in range(k + 1))
                assert sp.simplify(inner) == 0, f"Orthogonality failed for m={m}, k={k}, j={j}"

            # Check squared norm == gamma_{k, m}
            norm_sq = sp.Integer(0)
            for i1 in range(k + 1):
                for i2 in range(k + 1):
                    norm_sq += coeffs_P[i1] * coeffs_P[i2] * exact_gaussian_moment(2 * m + i1 + i2)
            gamma_km = sp.simplify(
                (sp.Integer(2) ** (k + m) / sp.sqrt(sp.pi))
                * sp.factorial(k // 2)
                * sp.gamma((k + 1) // 2 + m + sp.Rational(1, 2))
            )
            assert sp.simplify(norm_sq - gamma_km) == 0, f"gamma mismatch m={m}, k={k}: {norm_sq} vs {gamma_km}"

            # Special cases: gamma_{k, 0} == k!, gamma_{0, m} == (2m-1)!!
            if m == 0:
                assert sp.simplify(gamma_km - sp.factorial(k)) == 0
            if k == 0:
                assert sp.simplify(gamma_km - double_factorial_odd(m)) == 0

            # Exact penalty ratio identity
            prod_formula = sp.Rational(1)
            for j in range(1, (k // 2) + 1):
                prod_formula *= sp.Rational(2 * ((k + 1) // 2 + m + j) - 1, 2)
            prod_formula /= sp.factorial(k // 2)
            ratio_exact = sp.Rational(double_factorial_odd(k + m)) / gamma_km
            assert sp.simplify(ratio_exact - prod_formula) == 0
            if k <= 1:
                assert ratio_exact == 1
            else:
                assert ratio_exact > 1

            # Exact Gram matrix M_inf^{(m)} inversion for all k = 0..5
            M = sp.Matrix(k + 1, k + 1, lambda r, s: (
                ((-1) ** ((s - r) // 2)) * (C_sym ** (m + (r + s) // 2)) * exact_gaussian_moment(2 * m + r + s)
                if (r + s) % 2 == 0 else sp.Integer(0)
            ))
            e_k = sp.Matrix([1 if j == k else 0 for j in range(k + 1)])
            sol = M.LUsolve(e_k)
            min_val = sp.simplify(1 / sol[k])
            a_inf = [sp.simplify(sol[j] / sol[k]) for j in range(k + 1)]
            assert sp.simplify(min_val - gamma_km * (C_sym ** (k + m))) == 0
            for j in range(k + 1):
                if (k - j) % 2 == 0:
                    expected = ((-1) ** ((k - j) // 2)) * (C_sym ** ((k - j) // 2)) * coeffs_P[j]
                else:
                    expected = sp.Integer(0)
                assert sp.simplify(a_inf[j] - expected) == 0
    print("  [PASS] Generalized Hermite polynomials, gamma_{k,m}, M_inf^{(m)}, a_{inf,j}, and penalty ratios (m=0..3, k=0..5).")

    # 1B. Exact covariance Sigma determinant and m_0^T Sigma^{-1} m_0 for d = 1..5
    mu_s, v_s = sp.symbols("mu v", positive=True)
    for d in range(1, 6):
        ones = sp.ones(d, 1)
        Sigma = ((v_s + mu_s**2) / d) * sp.eye(d) - (mu_s**2 / d**2) * (ones * ones.T)
        det_expected = (v_s / d) * ((v_s + mu_s**2) / d) ** (d - 1)
        assert sp.simplify(Sigma.det() - det_expected) == 0
        m0 = (mu_s / d) * ones
        quad = (m0.T * Sigma.LUsolve(m0))[0]
        assert sp.simplify(quad - mu_s**2 / v_s) == 0
    print("  [PASS] Covariance determinant det(Sigma) and m_0^T Sigma^{-1} m_0 = mu^2/v (d=1..5).")

    # 1C. Exact determinant det(Q_d) = d^{-d} for d = 2..6
    for d in range(2, 7):
        ones = sp.ones(d - 1, 1)
        Qd = sp.Rational(1, d) * (sp.eye(d - 1) - sp.Rational(1, d) * (ones * ones.T))
        assert sp.simplify(Qd.det() - sp.Rational(1, d**d)) == 0
    print("  [PASS] Transverse quadratic form determinant det(Q_d) = d^{-d} (d=2..6).")

    # 1D. Exact two-atom witness inequalities (Theorem 1(3))
    s2_lo, s2_hi = Fraction(14142, 10000), Fraction(14143, 10000)
    s3_lo, s3_hi = Fraction(17320, 10000), Fraction(17321, 10000)
    assert s2_lo**2 < 2 < s2_hi**2
    assert s3_lo**2 < 3 < s3_hi**2
    assert (5 + 2 * s2_hi) / 4 < Fraction(1399, 1000) ** 2
    L_hi = Fraction(99, 100) * Fraction(1399, 1000)
    M_lo = Fraction(99, 100) * (1 + s2_lo) / s3_hi + Fraction(1, 75)
    M_hi = Fraction(99, 100) * (1 + s2_hi) / s3_lo + Fraction(1, 75)
    R_lo = Fraction(99, 100) * s2_lo
    assert L_hi < M_lo and M_hi < R_lo
    L_sp = sp.Rational(99, 100) * sp.sqrt((5 + 2 * sp.sqrt(2)) / 4)
    M_sp = sp.Rational(99, 100) * (1 + sp.sqrt(2)) / sp.sqrt(3) + sp.Rational(1, 75)
    R_sp = sp.Rational(99, 100) * sp.sqrt(2)
    assert sp.simplify(M_sp - L_sp) > 0 and sp.simplify(R_sp - M_sp) > 0
    print(f"  [PASS] Two-atom witness exact inequalities: {float(L_sp):.6f} < {float(M_sp):.6f} < {float(R_sp):.6f}.")

    # 1E. Exact Theorem 3 Legendre constants and Hardy saturation c^{atom}_{d,k} = 2^{d-1} for d=1..4
    # Exact Fourier coefficients of (3 - 2*sqrt(2)*cos(theta))^{-d}:
    # Since (3 - 2*sqrt(2)*cos(theta))^{-1} = sum_{n in Z} 2^{-|n|/2} e^{i n theta},
    # the d-fold convolution at index m is exact via generating function:
    # Let c_d(m) = (1/(2pi)) int (3 - 2 sqrt(2) cos theta)^{-d} e^{-i m theta} dtheta.
    # For w = e^{i theta}, (3 - 2 sqrt(2) cos theta)^{-d} = 2^{-d} (1 - w/sqrt(2))^{-d} (1 - w^{-1}/sqrt(2))^{-d}.
    # Exact coefficient of w^m (m >= 0) is:
    #   c_d(m) = 2^{-d} * sum_{j=0}^\infty C(d-1+j, d-1) C(d-1+j+m, d-1) * 2^{-(2j+m)/2}
    # Even cleaner: exact residue at w = 1/sqrt(2) via SymPy!
    w = sp.Symbol("w")
    for d in range(1, 5):
        # Compute c_d(m) = Res_{w = 1/sqrt(2)} [ w^{m - 1} * 2^{-d} (1 - w/sqrt(2))^{-d} (1 - 1/(sqrt(2) w))^{-d} ]
        # Simplify: (1 - 1/(sqrt(2) w))^{-d} = w^d (w - 1/sqrt(2))^{-d}, so pole at w = 1/sqrt(2) has order d!
        def c_d_exact(m_abs: int) -> sp.Expr:
            expr = sp.Rational(1, 2**d) * (w ** (m_abs + d - 1)) / ((1 - w / sp.sqrt(2)) ** d * (w - 1 / sp.sqrt(2)) ** d)
            return sp.simplify(sp.residue(expr, w, 1 / sp.sqrt(2)))

        # Check c_d(0) == P_{d-1}(3)
        P_d = sp.legendre(d - 1, 3)
        assert sp.simplify(c_d_exact(0) - P_d) == 0, f"Legendre mismatch d={d}"

        # Build exact (k+1)x(k+1) Gram matrix G_{r,s} = 2^{(r+s)/2} c_d(|r-s|) for k = d-1 and k = d
        c_cache = {m_abs: c_d_exact(m_abs) for m_abs in range(d + 2)}
        for k in [d - 1, d, d + 1]:
            G = sp.Matrix(k + 1, k + 1, lambda r, s: (sp.sqrt(2) ** (r + s)) * c_cache[abs(r - s)])
            ones = sp.ones(k + 1, 1)
            sol = G.LUsolve(ones)
            c_min = sp.simplify(1 / (ones.T * sol)[0])
            q_opt = [sp.simplify(sol[j] * c_min) for j in range(k + 1)]
            assert sp.simplify(c_min - sp.Integer(2 ** (d - 1))) == 0, f"Saturation fail d={d}, k={k}: {c_min}"
            # Expected coefficients of (2 - z)^{d-1}: (-1)^j * C(d-1, j) * 2^{d-1-j} for j <= d-1, else 0
            for j in range(k + 1):
                exp_c = ((-1) ** j) * sp.binomial(d - 1, j) * (2 ** (d - 1 - j)) if j <= d - 1 else 0
                assert sp.simplify(q_opt[j] - exp_c) == 0, f"q* fail d={d}, k={k}, j={j}: {q_opt[j]} vs {exp_c}"
    print("  [PASS] Pure-atom exact Legendre constants P_{d-1}(3) = [1, 3, 13, 63] and saturation at k=d-1 with q*(z)=(2-z)^{d-1} (d=1..4).")


def section2_subcritical_and_two_atom():
    print("\n=== Section 2: Numerical Diagnostics for Theorem 1(2) & 1(3) ===")

    # 2A. Scalar dominant-eigenvalue quadrature diagnostic for m = 0, 1, 2 and k = 0..3 (uniform cuts, d=1)
    # For uniform cuts: phi_1(t) = 3 / (3 + 2 i t), A = 4/3, mu = 2/3, v = 4/9, C = 8,
    # det(Sigma) = (4/(9d)) * (8/(9d))^{d-1}, |c_0(t)|^2 = 2 / ((1/4 + t^2)(9/4 + t^2)).
    # Diagnostic note: this scalar quadrature drops ||rho_xi||_2^2 in the integrand and the matching
    # limiting density norm ||rho||_2^{2d} in c_star (for uniform cuts U_0 1 = 4 - 2 sqrt(x) - 2 sqrt(1-x)
    # is nonconstant, so ||rho||_2^2 > 1); it therefore checks only the scalar factor gamma_{k,m} C^{k+m}
    # and the rescaled polynomial coefficients a_{inf,j}, not the full operator constant.
    A = 4.0 / 3.0
    C = 8.0
    mu = 2.0 / 3.0
    v = 4.0 / 9.0

    # High-accuracy Gauss-Legendre quadrature on [-tau_max, tau_max] in scaled variable tau = sqrt(D)*t
    xs, ws = np.polynomial.legendre.leggauss(240)
    tau_max = 12.0
    taus = tau_max * xs
    wt = tau_max * ws

    # Test d=1 with H(z) = ((z-A)/(1-A))^m * H_tilde(z) for (m=0, H_tilde=1), (m=1, H_tilde=2z-1), (m=2, H_tilde=1)
    cases = [
        ("m=0, H=1", 0, lambda z: np.ones_like(z), 1.0),
        ("m=1, H=(2z-1)*(z-A)/(1-A)", 1, lambda z: 2.0 * z - 1.0, 2.0 * A - 1.0),
        ("m=2, H=((z-A)/(1-A))^2", 2, lambda z: np.ones_like(z), 1.0),
    ]
    D_large = 10_000_000
    t_grid = taus / math.sqrt(D_large)
    phi = 3.0 / (3.0 + 2j * t_grid)
    c0_sq = 2.0 / ((0.25 + t_grid**2) * (2.25 + t_grid**2))
    det_Sigma_1 = v
    c_star_1 = (32.0 / 9.0) / math.sqrt(4.0 * math.pi * det_Sigma_1)  # without ||rho||^2 factor

    x_sym = sp.Symbol("x")
    for label, m, H_tilde_fn, H_tilde_A in cases:
        z = A * phi
        H_val = ((z - A) / (1.0 - A)) ** m * H_tilde_fn(z)
        w_D = math.sqrt(D_large) * (z - A) / (1.0 - A)
        base_wt = (1.0 / (2.0 * math.pi * math.sqrt(D_large))) * wt * (np.abs(phi) ** (2 * D_large)) * c0_sq * (np.abs(H_val) ** 2)

        for k in range(4):
            # Build (k+1)x(k+1) rescaled Gram matrix M_D^{(m)}
            norm_fac = c_star_1 * (H_tilde_A**2) * (D_large ** (-0.5 - m))
            V = np.array([w_D**r for r in range(k + 1)])
            M_D = np.real((V.conj() * base_wt) @ V.T) / norm_fac
            v_D = np.array([D_large ** (-(k - j) / 2.0) for j in range(k + 1)])
            sol = np.linalg.solve(M_D, v_D)
            v_ratio_num = 1.0 / float(np.dot(v_D, sol))
            a_D = sol * v_ratio_num

            gamma_km = float(
                (2.0 ** (k + m) / math.sqrt(math.pi))
                * math.factorial(k // 2)
                * math.gamma((k + 1) // 2 + m + 0.5)
            )
            pred = gamma_km * (C ** (k + m))
            rel_err = abs(v_ratio_num - pred) / pred
            assert rel_err < 1e-4, f"Subcritical mismatch {label}, k={k}: got {v_ratio_num}, pred {pred}"

            # Check optimal rescaled polynomial coefficients a_D -> a_inf (relative to ||a_inf||_inf)
            P_km = sp.Poly(generalized_hermite_poly(k, m, x_sym), x_sym).all_coeffs()[::-1]
            a_inf = np.array([
                float(((-1) ** ((k - j) // 2)) * (C ** ((k - j) // 2)) * P_km[j]) if (k - j) % 2 == 0 else 0.0
                for j in range(k + 1)
            ])
            rel_coeff_err = float(np.max(np.abs(a_D - a_inf))) / max(1.0, float(np.max(np.abs(a_inf))))
            assert rel_coeff_err < 1e-2, f"Coeff limit mismatch {label}, k={k}: {a_D} vs {a_inf}"
    print("  [PASS] Scalar dominant-eigenvalue quadrature diagnostic (d=1 uniform, ||rho||^2 omitted; m=0,1,2; k=0..3; D=10^7).")

    # 2B. Scalar dominant-eigenvalue quadrature diagnostic for asymmetric Beta(2, 5) in d=2 (m=1, k=0,1,2)
    # Again omits ||rho_xi||_2^2 and ||rho||_2^{2d}; checks gamma_{k,1} C^{k+1} and rescaled coefficients a_{inf,j}.
    # For V ~ Beta(2, 5): f_V(v) = 30 v (1-v)^4.
    # Compute A, mu, v, C and characteristic function phi_1(t) numerically via Gauss-Legendre on [0,1].
    u_gl, w_gl = np.polynomial.legendre.leggauss(120)
    v_pts = 0.5 * (u_gl + 1.0)
    v_wts = 0.5 * w_gl
    fV = 30.0 * v_pts * ((1.0 - v_pts) ** 4)
    A_b = float(np.sum(v_wts * fV * (np.sqrt(v_pts) + np.sqrt(1.0 - v_pts))))
    log_v = -np.log(v_pts)
    log_1mv = -np.log(1.0 - v_pts)
    mu_b = float(np.sum(v_wts * fV * (np.sqrt(v_pts) * log_v + np.sqrt(1.0 - v_pts) * log_1mv))) / A_b
    m2_b = float(np.sum(v_wts * fV * (np.sqrt(v_pts) * log_v**2 + np.sqrt(1.0 - v_pts) * log_1mv**2))) / A_b
    v_b = m2_b - mu_b**2
    C_b = (A_b**2) * (mu_b**2) / (2.0 * v_b * ((A_b - 1.0) ** 2))
    det_Sigma_2 = (v_b / 2.0) * ((v_b + mu_b**2) / 2.0)
    c_star_2 = ((32.0 / 9.0) ** 2) / (4.0 * math.pi * math.sqrt(det_Sigma_2))

    # 2D Gauss-Legendre in (tau1, tau2) on [-10, 10]^2
    x2, w2 = np.polynomial.legendre.leggauss(56)
    t2 = 10.0 * x2
    wt2 = 10.0 * w2
    D2 = 2_000_000
    t1d = t2 / math.sqrt(D2)
    # phi_1(t) = (1/A_b) int fV(v) (v^{1/2 + it} + (1-v)^{1/2 + it}) dv
    phi1 = np.array([
        np.sum(v_wts * fV * (v_pts ** (0.5 + 1j * tt) + (1.0 - v_pts) ** (0.5 + 1j * tt))) / A_b
        for tt in t1d
    ])
    c0_1d = 2.0 / ((0.25 + t1d**2) * (2.25 + t1d**2))
    PHI = 0.5 * (phi1[:, None] + phi1[None, :])
    C0_2D = np.outer(c0_1d, c0_1d)
    W2D = np.outer(wt2, wt2) / ((2.0 * math.pi) ** 2 * D2)
    z2 = A_b * PHI
    m_b = 1
    H2 = (z2 - A_b) / (1.0 - A_b)
    w_D2 = math.sqrt(D2) * (z2 - A_b) / (1.0 - A_b)
    base_wt2 = W2D * (np.abs(PHI) ** (2 * D2)) * C0_2D * (np.abs(H2) ** 2)
    for k in range(3):
        norm_fac = c_star_2 * (D2 ** (-1.0 - m_b))
        M_D2 = np.zeros((k + 1, k + 1))
        for r in range(k + 1):
            for s in range(k + 1):
                M_D2[r, s] = float(np.real(np.sum(base_wt2 * (w_D2.conj() ** r) * (w_D2**s)))) / norm_fac
        v_D2 = np.array([D2 ** (-(k - j) / 2.0) for j in range(k + 1)])
        sol2 = np.linalg.solve(M_D2, v_D2)
        v_num = 1.0 / float(v_D2 @ sol2)
        a_D2 = sol2 * v_num
        gamma_km = float((2.0 ** (k + m_b) / math.sqrt(math.pi)) * math.factorial(k // 2) * math.gamma((k + 1) // 2 + m_b + 0.5))
        pred = gamma_km * (C_b ** (k + m_b))
        assert abs(v_num - pred) / pred < 5e-3, f"Beta(2,5) d=2 m=1 k={k} mismatch: {v_num} vs {pred}"
        P_km = sp.Poly(generalized_hermite_poly(k, m_b, x_sym), x_sym).all_coeffs()[::-1]
        a_inf2 = np.array([
            float(((-1) ** ((k - j) // 2)) * (C_b ** ((k - j) // 2)) * P_km[j]) if (k - j) % 2 == 0 else 0.0
            for j in range(k + 1)
        ])
        rel_coeff_err2 = float(np.max(np.abs(a_D2 - a_inf2))) / max(1.0, float(np.max(np.abs(a_inf2))))
        assert rel_coeff_err2 < 2e-2, f"Beta(2,5) d=2 m=1 k={k} coeff mismatch: {a_D2} vs {a_inf2}"
    print(f"  [PASS] Scalar dominant-eigenvalue quadrature diagnostic (d=2 Beta(2,5), ||rho||^4 omitted; m=1; k=0..2; A={A_b:.4f}, C={C_b:.4f}).")

    # 2C. Finite-dimensional Galerkin compression diagnostic (N=200 piecewise-constant basis)
    # Computes the compressed operator norm of U_0[(delta_(1/3)+delta_(2/3))/2] (a lower bound on the
    # continuum L^2 norm) and checks consistency with the proved upper bound sqrt((5+2*sqrt(2))/4).
    # No normalized iterates A^{-n} U_0^n 1 are computed here.
    def build_U_atom(a_val, N):
        M = np.zeros((N, N))
        h = 1.0 / N
        for j in range(N):
            u, v = j * h, (j + 1) * h
            for lo, hi, scale in [(a_val * u, a_val * v, a_val ** (-0.5)), (a_val + (1.0 - a_val) * u, a_val + (1.0 - a_val) * v, (1.0 - a_val) ** (-0.5))]:
                i0 = max(0, int(math.floor(lo * N)))
                i1 = min(N - 1, int(math.floor(hi * N)))
                for i in range(i0, i1 + 1):
                    ov = min((i + 1) * h, hi) - max(i * h, lo)
                    if ov > 0:
                        M[i, j] += ov * N * scale
        return M

    N_grid = 200
    U_sym = 0.5 * (build_U_atom(1.0 / 3.0, N_grid) + build_U_atom(2.0 / 3.0, N_grid))
    op_norm_num = float(np.linalg.svd(U_sym, compute_uv=False)[0])
    bound_exact = math.sqrt((5.0 + 2.0 * math.sqrt(2.0)) / 4.0)
    assert op_norm_num <= bound_exact + 1e-12
    print(f"  [PASS] Galerkin compression norm diagnostic (N={N_grid}): ||P_N U_0[(delta_(1/3)+delta_(2/3))/2] P_N|| = {op_norm_num:.6f} <= {bound_exact:.6f} < sqrt(2).")


def section3_supercritical():
    print("\n=== Section 3: Finite-Depth Monte Carlo Diagnostic for Theorem 2 (d=1 Supercritical) ===")
    # Strongly supercritical single-atom mixture: a = 0.002, eps = 0.9, g = Unif(0,1)
    # A = 0.9*(sqrt(0.002) + sqrt(0.998)) + 0.1*(4/3) = 1.07268..., sqrt(2)*eps = 1.27279... > A
    # Finite-depth diagnostic only (d=1, D in {2,4,6,8}); does not test Wold or Wiener convergence.
    a = 0.002
    eps = 0.9
    A_val = eps * (math.sqrt(a) + math.sqrt(1.0 - a)) + (1.0 - eps) * (4.0 / 3.0)
    s2e = math.sqrt(2.0) * eps
    assert s2e > A_val

    # 3A. Exact-rational-endpoint 1D tree-pair Monte Carlo for D = 2, 4, 6, 8.
    # At depth 9, a^9 = (1/500)^9 = 5.12e-25 is below binary64 spacing 2^(-53) immediately below 1
    # (and below 2^(-52)); representing every endpoint as an exact rational numerator over the common
    # denominator BASE**(D + 1), where BASE = lcm(500, 2^53) = 125 * 2^53, makes every atom cut (1/500)
    # and dyadic uniform grid cut (u / 2^53, 1 <= u <= 2^53 - 1) an exact zero-remainder division,
    # guaranteeing strictly positive leaf widths and zero rounding degeneracy for all possible draws
    # (leaf-pair overlaps are accumulated in binary64).
    A_DEN = 500
    U_DEN = 1 << 53
    BASE = math.lcm(A_DEN, U_DEN)  # 125 * 2^53
    assert BASE == 125 * U_DEN

    # Worst-case boundary check: 9 successive left cuts of 1 / 2^53 remain exact and strictly positive.
    w_min = BASE**9
    for _ in range(9):
        w_min, rem_min = divmod(w_min, U_DEN)
        assert rem_min == 0 and w_min > 0

    def sample_leaves_pair(D, rng):
        scale_int = BASE ** (D + 1)
        pts = [0, scale_int]
        for step in range(D + 1):
            if step == D:
                pts_D = pts
            n = len(pts) - 1
            is_atom = rng.random(n) < eps
            unif_ints = rng.integers(1, U_DEN, size=n, dtype=np.int64)
            nxt = [0] * (2 * n + 1)
            nxt[0::2] = pts
            for idx in range(n):
                lo = pts[idx]
                hi = pts[idx + 1]
                w = hi - lo
                assert w > 0, f"Zero-width leaf encountered at step {step}"
                if is_atom[idx]:
                    q, rem = divmod(w, A_DEN)
                    assert rem == 0, f"Inexact atom split at step {step}"
                    mid = lo + q
                else:
                    q, rem = divmod(w, U_DEN)
                    assert rem == 0, f"Inexact uniform split at step {step}"
                    mid = lo + q * int(unif_ints[idx])
                assert lo < mid < hi, f"Degenerate split encountered at step {step}"
                nxt[2 * idx + 1] = mid
            pts = nxt
        return pts_D, pts

    def overlap_hs(p1, p2):
        i = j = 0
        n1, n2 = len(p1) - 1, len(p2) - 1
        tot = 0.0
        while i < n1 and j < n2:
            lo = p1[i] if p1[i] > p2[j] else p2[j]
            hi = p1[i + 1] if p1[i + 1] < p2[j + 1] else p2[j + 1]
            if hi > lo:
                ov = hi - lo
                w1 = p1[i + 1] - p1[i]
                w2 = p2[j + 1] - p2[j]
                tot += (ov / w1) * (ov / w2)
            if p1[i + 1] < p2[j + 1]:
                i += 1
            else:
                j += 1
        return tot

    rng = np.random.default_rng(2026)
    estimates = []
    for D in [2, 4, 6, 8]:
        nsamp = 1500
        s00 = s01 = s11 = 0.0
        for _ in range(nsamp):
            p1, p1_next = sample_leaves_pair(D, rng)
            p2, p2_next = sample_leaves_pair(D, rng)
            s00 += overlap_hs(p1, p2)
            s01 += overlap_hs(p1, p2_next)
            s11 += overlap_hs(p1_next, p2_next)
        scale = (2.0 * eps**2) ** D
        m00, m01, m11 = s00 / (nsamp * scale), s01 / (nsamp * scale), s11 / (nsamp * scale)
        G = np.array([[m00, m01], [m01, m11]])
        b = np.ones(2)
        v1 = 1.0 / float(b @ np.linalg.solve(G, b))
        ratio_v1_v0 = v1 / m00
        # Finite-depth diagnostic thresholds: values strictly above 1, bounded below 2.5, and V1/V0 > 0.90
        assert 1.1 < m00 < 2.5, f"Unexpected finite-depth supercritical estimate at D={D}: {m00}"
        assert ratio_v1_v0 > 0.90, f"Unexpected finite-depth V1/V0 at D={D}: {ratio_v1_v0}"
        estimates.append((D, m00, ratio_v1_v0))
    summary = ", ".join(f"D={D}: ({m00:.3f}, {r:.3f})" for D, m00, r in estimates)
    print(f"  [PASS] Finite-depth d=1 supercritical MC diagnostic (a={a}, eps={eps}, exact rational denom=(125*2^53)^(D+1), 0 degenerate leaves): {summary}.")


def section4_pure_atom_finite_D():
    print("\n=== Section 4: Finite-D Diagnostics for Theorem 3 (Pure-Atom Splits) ===")

    # 4A. Exact rational 1D a-independence of <T_{D1}, T_{D2}>_HS across a in {1/2, 1/3, 1/7} (d=1 only)
    def det_leaves_1d_exact(D, a_frac):
        pts = [Fraction(0), Fraction(1)]
        for _ in range(D):
            nxt = [pts[0]]
            for i in range(len(pts) - 1):
                nxt.append(pts[i] + a_frac * (pts[i + 1] - pts[i]))
                nxt.append(pts[i + 1])
            pts = nxt
        return pts

    def overlap_1d_exact(p1, p2):
        tot = Fraction(0)
        for i in range(len(p1) - 1):
            for j in range(len(p2) - 1):
                lo = max(p1[i], p2[j])
                hi = min(p1[i + 1], p2[j + 1])
                if hi > lo:
                    tot += (hi - lo) ** 2 / ((p1[i + 1] - p1[i]) * (p2[j + 1] - p2[j]))
        return tot

    for a_frac in [Fraction(1, 2), Fraction(1, 3), Fraction(1, 7)]:
        for D1 in range(5):
            for D2 in range(5):
                ov = overlap_1d_exact(det_leaves_1d_exact(D1, a_frac), det_leaves_1d_exact(D2, a_frac))
                assert ov == Fraction(2 ** min(D1, D2)), f"Exact 1D overlap mismatch for a={a_frac}, D1={D1}, D2={D2}"
    print("  [PASS] Exact rational 1D pure-atom overlap <T_{D1}, T_{D2}>_HS = 2^{min(D1,D2)} for a in {1/2, 1/3, 1/7} (0<=D1,D2<=4).")

    # 4B. Floating-point finite-D diagnostic in d=2 (D=200): approach to P_1(3) = 3, saturation c_{2,1} = c_{2,2} = 2, q* -> 2 - z
    D_check = 200
    G = np.zeros((3, 3))
    for r in range(3):
        for s in range(r, 3):
            D1, D2 = D_check + r, D_check + s
            p1 = np.array([math.exp(math.lgamma(D1 + 1) - math.lgamma(m + 1) - math.lgamma(D1 - m + 1) - D1 * math.log(2)) for m in range(D1 + 1)])
            p2 = np.array([math.exp(math.lgamma(D2 + 1) - math.lgamma(n + 1) - math.lgamma(D2 - n + 1) - D2 * math.log(2)) for n in range(D2 + 1)])
            m = np.arange(D1 + 1)[:, None]
            n = np.arange(D2 + 1)[None, :]
            ex = np.minimum(m, n) + np.minimum(D1 - m, D2 - n) - D_check
            val = float(p1 @ (2.0**ex) @ p2)
            G[r, s] = G[s, r] = val

    norm_d2 = 2.0 / math.sqrt(4.0 * math.pi * D_check)  # = 1 / sqrt(pi * D)
    c0 = G[0, 0] / norm_d2
    b1 = np.ones(2)
    sol1 = np.linalg.solve(G[:2, :2], b1)
    c1 = (1.0 / float(b1 @ sol1)) / norm_d2
    q1 = sol1 / np.sum(sol1)
    b2 = np.ones(3)
    sol2 = np.linalg.solve(G, b2)
    c2 = (1.0 / float(b2 @ sol2)) / norm_d2
    q2 = sol2 / np.sum(sol2)

    assert abs(c0 - 3.0) / 3.0 < 0.025
    assert abs(c1 - 2.0) / 2.0 < 0.015
    assert abs(c2 - 2.0) / 2.0 < 0.015
    assert abs(c1 - c2) < 1e-3  # saturation at k = d - 1 = 1
    assert np.max(np.abs(q1 - np.array([2.0, -1.0]))) < 0.02
    assert np.max(np.abs(q2 - np.array([2.0, -1.0, 0.0]))) < 0.02
    print(f"  [PASS] d=2 floating-point diagnostic (D={D_check}): c0={c0:.4f} (lim 3), c1={c1:.4f} (lim 2), c2={c2:.4f} (lim 2), q1*={np.round(q1, 4)} (lim [2,-1]).")

    # 4C. Finite Fourier-grid (M=128) floating-point diagnostic in d=3 (D=80) via (7.2):
    # approach to P_2(3) = 13 and saturation at 4 for both k=2 and k=3.
    M = 128
    th = 2.0 * math.pi * np.arange(M) / M
    w_1d = 1.0 / (3.0 - 2.0 * math.sqrt(2.0) * np.cos(th))
    # Build discrete 3D average F(i, j) = (1/M) sum_k w[k] w[k+i] w[k+j]
    F_mat = np.zeros((M, M))
    for k_idx in range(M):
        ws = np.roll(w_1d, -k_idx)
        F_mat += w_1d[k_idx] * np.outer(ws, ws)
    F_mat /= M

    U, V = np.meshgrid(th, th, indexing="ij")
    S_grid = (np.exp(1j * U) + np.exp(1j * V) + 1.0) / 3.0
    D3 = 80
    norm_d3 = (3.0**1.5) / (4.0 * math.pi * D3)
    val_d3_p1 = float(np.mean((np.abs(S_grid) ** (2 * D3)) * F_mat)) / norm_d3
    # Build 4x4 Gram matrix G3 for r, s in {0, 1, 2, 3} to test both k=2 and k=3
    G3 = np.zeros((4, 4))
    S_pow_D = np.abs(S_grid) ** (2 * D3)
    for r in range(4):
        for s in range(r, 4):
            phase = np.exp(1j * (s - r) * th)
            F_rs = np.zeros((M, M), dtype=complex)
            for k_idx in range(M):
                ws = np.roll(w_1d, -k_idx)
                F_rs += (phase[k_idx] * w_1d[k_idx]) * np.outer(ws, ws)
            F_rs /= M
            ker = (2.0 ** ((r + s) / 2.0)) * S_pow_D * (S_grid.conj() ** r) * (S_grid**s)
            val = float(np.real(np.mean(ker * F_rs))) / norm_d3
            G3[r, s] = G3[s, r] = val
    b3_2 = np.ones(3)
    sol3_2 = np.linalg.solve(G3[:3, :3], b3_2)
    c3_2 = 1.0 / float(b3_2 @ sol3_2)
    q3_2 = sol3_2 * c3_2
    b3_3 = np.ones(4)
    sol3_3 = np.linalg.solve(G3, b3_3)
    c3_3 = 1.0 / float(b3_3 @ sol3_3)
    q3_3 = sol3_3 * c3_3
    assert abs(val_d3_p1 - 13.0) / 13.0 < 0.16  # O(1/D) correction at D=80 gives ~11.07 vs 13
    assert abs(c3_2 - 4.0) / 4.0 < 0.05
    assert abs(c3_3 - 4.0) / 4.0 < 0.05
    assert abs(c3_2 - c3_3) < 0.02  # saturation at k = d - 1 = 2
    assert np.max(np.abs(q3_2 - np.array([4.0, -4.0, 1.0]))) < 0.35
    assert np.max(np.abs(q3_3 - np.array([4.0, -4.0, 1.0, 0.0]))) < 0.35
    print(f"  [PASS] d=3 finite Fourier-grid diagnostic (M={M}, D={D3}): c0={val_d3_p1:.4f} (lim 13), c2={c3_2:.4f}, c3={c3_3:.4f} (lim 4), q3*={np.round(q3_3, 3)} (lim [4,-4,1,0]).")


if __name__ == "__main__":
    t0 = time.time()
    section1_exact_symbolic()
    section2_subcritical_and_two_atom()
    section3_supercritical()
    section4_pure_atom_finite_D()
    print(f"\nALL VERIFICATION CHECKS PASSED in {time.time() - t0:.2f}s.")
