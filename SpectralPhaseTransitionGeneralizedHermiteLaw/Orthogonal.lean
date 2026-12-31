/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Expansion
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Gaussian

/-!
# Orthogonality for the even and odd families
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem hermite_monomial (k m j : ℕ) (hj : j < k) :
    ∫ x : ℝ, (genHermite k m).eval x * x^j * (x^(2*m) * Real.exp (-x^2/2)) = 0 := by
  let b := k % 2
  let r := k / 2
  have hb : b ≤ 1 := by unfold b; omega
  have hk : k = 2*r+b := by unfold b r; omega
  rw [hk, hermite_expansion r b m hb]
  have he (a x : ℝ) (s : ℕ) : a * x^(2*s+b) * x^j * (x^(2*m) * Real.exp (-x^2/2)) =
      a * (x^(2*s+b+j+2*m) * Real.exp (-x^2/2)) := by rw [pow_add x (2*s+b+j) (2*m), pow_add x (2*s+b) j]; ring
  simp_rw [eval_finsetSum, Polynomial.eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul, he]
  rw [integral_finsetSum _ fun s _ => (integrable_gaussian_pow _).const_mul _]
  simp_rw [integral_const_mul]
  by_cases h : j % 2 = b
  · let l := j / 2
    have hl : l < r := by unfold l; omega
    have hi (s : ℕ) : 2*s+b+j+2*m = 2*(m+b+s+l) := by unfold l; omega
    simp_rw [hi, gaussian_even_moment]
    exact lagCoeff_sum r (m+b) l hl
  · apply Finset.sum_eq_zero
    intro s _
    rw [gaussian_odd_moment (show Odd (2*s+b+j+2*m) by rw [Nat.odd_iff]; omega), mul_zero]

theorem integrable_poly_pair (p q : ℝ[X]) (m : ℕ) :
    Integrable (fun x : ℝ => p.eval x * q.eval x * (x^(2*m) * Real.exp (-x^2/2))) := by
  have h := integrable_gaussian_poly (p*q*X^(2*m))
  simp_rw [Polynomial.eval_mul, eval_pow, eval_X, mul_assoc] at h
  simpa only [mul_assoc] using h

theorem hermite_orthogonal (k m : ℕ) (q : ℝ[X]) (hq : q.degree < k) :
    ∫ x : ℝ, (genHermite k m).eval x * q.eval x * (x^(2*m) * Real.exp (-x^2/2)) = 0 := by
  by_cases h : q = 0
  · simp [h]
  have hd := (natDegree_lt_iff_degree_lt h).mpr hq
  have he (a u v w : ℝ) : u * (a*v) * w = a * (u*v*w) := by ring
  simp_rw [eval_eq_sum_range' hd, Finset.mul_sum, Finset.sum_mul, he (q.coeff _)]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [integral_const_mul, hermite_monomial _ _ _ (Finset.mem_range.mp hi), mul_zero]
  intro i _
  simpa only [eval_pow, eval_X] using (integrable_poly_pair (genHermite k m) (X^i) m).const_mul (q.coeff i)

end SpectralPhaseTransitionGeneralizedHermiteLaw
