/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Orthogonal

/-!
# Uniqueness for the generalized Hermite weight
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Positive definiteness used to identify the minimizing polynomial. -/
theorem weighted_square_pos (m : ℕ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < ∫ x : ℝ, p.eval x * p.eval x * (x^(2*m) * Real.exp (-x^2/2)) := by
  have h : ∃ x : ℝ, (p * X^m).eval x ≠ 0 := by
    by_contra! he
    have h0 : p * X^m = 0 := Polynomial.funext fun x => by rw [he, eval_zero]
    exact (mul_ne_zero hp (pow_ne_zero _ X_ne_zero)) h0
  obtain ⟨x, hx⟩ := h
  rw [eval_mul, eval_pow, eval_X] at hx
  apply integral_pos_of_integrable_nonneg_nonzero (x := x) _ (integrable_poly_pair p p m)
  · intro y
    change 0 ≤ p.eval y * p.eval y * (y^(2*m) * Real.exp (-y^2/2))
    rw [← sq, pow_mul]
    positivity
  · rw [← sq, pow_mul, pow_right_comm, ← mul_assoc, ← mul_pow]
    exact mul_ne_zero (pow_ne_zero _ hx) (Real.exp_pos _).ne'
  · fun_prop

/-- The Laguerre formulas define the unique monic orthogonal polynomials for each
nonnegative integral weight exponent parameter. The unweighted constant is factorial. -/
theorem genHermite_characterization (k m : ℕ) :
    ((genHermite k m).Monic ∧ (genHermite k m).natDegree = k ∧
      ∀ q : ℝ[X], q.degree < k →
        ∫ x : ℝ, (genHermite k m).eval x * q.eval x * (x ^ (2 * m) * Real.exp (-x ^ 2 / 2)) = 0) ∧
    (∀ p : ℝ[X], p.Monic → p.natDegree = k →
      (∀ q : ℝ[X], q.degree < k →
        ∫ x : ℝ, p.eval x * q.eval x * (x ^ (2 * m) * Real.exp (-x ^ 2 / 2)) = 0) →
      p = genHermite k m) ∧
    hermiteConst k 0 = k ! := by
  obtain ⟨hg,hd⟩ := hermite_monic k m
  refine ⟨⟨hg, hd, hermite_orthogonal k m⟩, ?_, hermiteConst_zero_right k⟩
  intro p hp he ho
  let q := p - genHermite k m
  have hdeg : p.degree = k := by rw [degree_eq_natDegree hp.ne_zero, he]
  have hdeg' : (genHermite k m).degree = k := by rw [degree_eq_natDegree hg.ne_zero, hd]
  have hq : q.degree < k := (degree_sub_lt_left (hdeg.trans hdeg'.symm)
    hp.ne_zero (hp.trans hg.symm)).trans_eq hdeg
  by_contra hn
  have hv := weighted_square_pos m (show q ≠ 0 from sub_ne_zero.mpr hn)
  have hs (x : ℝ) : q.eval x * q.eval x * (x^(2*m) * Real.exp (-x^2/2)) =
      p.eval x * q.eval x * (x^(2*m) * Real.exp (-x^2/2)) -
      (genHermite k m).eval x * q.eval x * (x^(2*m) * Real.exp (-x^2/2)) := by
    rw [← sub_mul, ← sub_mul, ← eval_sub]
  simp_rw [hs] at hv
  rw [integral_sub (integrable_poly_pair p q m) (integrable_poly_pair _ q m),
    ho q hq, hermite_orthogonal k m q hq, sub_zero] at hv
  exact (lt_irrefl _) hv

end SpectralPhaseTransitionGeneralizedHermiteLaw
