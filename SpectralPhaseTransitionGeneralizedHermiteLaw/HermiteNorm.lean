/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Hermite

/-!
# The squared Gaussian norm of the generalized Hermite polynomial
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- At the top degree the forward difference gives a factorial instead of zero. -/
theorem lagCoeff_sum_top (r t : ℕ) :
    ∑ s ∈ Finset.range (r+1), lagCoeff r t s *
      ((2:ℝ)^(1/2:ℝ) * 2^(t+s+r) * Real.Gamma (↑(t+s+r) + 1/2)) =
      (2^(1/2:ℝ) * 2^(r+t+r) * Real.Gamma (t+r+1/2)) * r ! := by
  let P : ℝ[X] := ∏ i ∈ Finset.range r, (X + C (i:ℝ))
  have hm : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have hd : P.natDegree = r := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have he := congrFun P.fwdDiff_iter_degree_eq_factorial ((t:ℝ)+1/2)
  rw [hd, fwdDiff_iter_eq_sum_shift, hm, one_smul] at he
  simp only [P, eval_prod, eval_add, eval_X, eval_C, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, nsmul_eq_mul, mul_one,
    Pi.natCast_apply] at he
  rw [← he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => lagCoeff_gamma _ _ _ _ (Finset.mem_range_succ_iff.mp hs)

theorem hermite_top_moment (k m : ℕ) :
    ∫ x : ℝ, (genHermite k m).eval x * x^k * (x^(2*m) * Real.exp (-x^2/2)) =
      √(2*Real.pi) * hermiteConst k m := by
  let b := k % 2
  let r := k / 2
  have hb : b ≤ 1 := by unfold b; omega
  have hk : k = 2*r+b := by unfold b r; omega
  have hex := hermite_expansion r b m hb
  rw [← hk] at hex
  rw [hex]
  have he (a x : ℝ) (s : ℕ) : a * x^(2*s+b) * x^k * (x^(2*m) * Real.exp (-x^2/2)) =
      a * (x^(2*(m+b+s+r)) * Real.exp (-x^2/2)) := by
    rw [show 2*(m+b+s+r) = 2*s+b+k+2*m by omega, pow_add x (2*s+b+k) (2*m),
      pow_add x (2*s+b) k]
    ring
  simp_rw [eval_finsetSum, Polynomial.eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul, he]
  rw [integral_finsetSum _ fun s _ => (integrable_gaussian_pow _).const_mul _]
  simp_rw [integral_const_mul, gaussian_even_moment]
  rw [lagCoeff_sum_top, hermiteConst, show (k+1)/2 = b+r by unfold r b; omega,
    show r+(m+b)+r = k+m by omega, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow 2,
    Nat.cast_add, Nat.cast_add, show (m:ℝ)+b+r = b+r+m by ring]
  change _ = _ * (2^(k+m) / √Real.pi * (r ! : ℝ) * _)
  field_simp

/-- The constant in the variance equivalent is the normalized weighted squared norm. -/
theorem hermite_norm (k m : ℕ) :
    ∫ x : ℝ, (genHermite k m).eval x ^ 2 * (x^(2*m) * Real.exp (-x^2/2)) =
      √(2*Real.pi) * hermiteConst k m := by
  obtain ⟨hp,hd⟩ := hermite_monic k m
  have hdeg : (genHermite k m).degree = k := by rw [degree_eq_natDegree hp.ne_zero, hd]
  have hq := (degree_sub_lt_left (hdeg.trans (degree_X_pow k).symm) hp.ne_zero
    (hp.trans (monic_X_pow k).symm)).trans_eq hdeg
  have h := hermite_orthogonal k m _ hq
  simp_rw [eval_sub, mul_sub, sub_mul] at h
  rw [integral_sub (integrable_poly_pair _ _ _) (integrable_poly_pair _ _ _)] at h
  simp only [eval_pow, eval_X, sub_eq_zero] at h
  simp_rw [sq ((genHermite k m).eval _), h, hermite_top_moment]

end SpectralPhaseTransitionGeneralizedHermiteLaw
