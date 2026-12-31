/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Half-integer gamma values and the exact penalty for fixed mixing polynomials
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem hermiteConst_pos (k m : ℕ) : 0 < hermiteConst k m := by
  unfold hermiteConst
  exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

theorem hermiteConst_zero_left (m : ℕ) : hermiteConst 0 m = (2 * m - 1)‼ := by
  unfold hermiteConst
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, Nat.cast_zero,
    show (0 + 1) / 2 = (0 : ℕ) by decide, Real.Gamma_nat_add_half]
  field_simp

theorem hermiteConst_zero_right (k : ℕ) : hermiteConst k 0 = k ! := by
  have h : k ! = (2 * (k / 2))‼ * (2 * ((k + 1) / 2) - 1)‼ := by
    cases k with
    | zero => rfl
    | succ n =>
      rw [Nat.factorial_eq_mul_doubleFactorial]
      rcases Nat.even_or_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [show 2 * ((n + 1) / 2) = n by omega,
          show 2 * ((n + 1 + 1) / 2) - 1 = n + 1 by omega, mul_comm]
      · rw [show 2 * ((n + 1) / 2) = n + 1 by omega,
          show 2 * ((n + 1 + 1) / 2) - 1 = n by omega]
  rw [h, Nat.doubleFactorial_two_mul, hermiteConst, Nat.cast_zero, add_zero, add_zero,
    Real.Gamma_nat_add_half]
  push_cast
  rw [show (2 : ℝ) ^ k = 2 ^ (k / 2) * 2 ^ ((k + 1) / 2) by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The finite product left by cancellation of the two gamma factors. -/
theorem gammaHalf_prod (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    Real.Gamma (x + n + 1 / 2) =
      Real.Gamma (x + 1 / 2) * ∏ j ∈ Finset.Icc 1 n, (x + j - 1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, Nat.cast_succ,
      show x + (n + 1) + 1 / 2 = x + n + 1 / 2 + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    ring

theorem price_product (k m : ℕ) :
    ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m =
      1 / ((k / 2)! : ℝ) *
        ∏ j ∈ Finset.Icc 1 (k / 2), ((((k + 1) / 2 : ℕ) : ℝ) + m + j - 1 / 2) := by
  have he : ((k : ℝ) + m) = (((k + 1) / 2 : ℕ) : ℝ) + m + ((k / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show k + m = (k + 1) / 2 + m + k / 2 by omega)
  have hg := Real.Gamma_pos_of_pos
    (show 0 < (((k + 1) / 2 : ℕ) : ℝ) + m + 1 / 2 by positivity)
  rw [← mul_add, ← hermiteConst_zero_left, hermiteConst, hermiteConst]
  simp only [zero_add, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, mul_one,
    show 1 / 2 = (0 : ℕ) by decide, Nat.cast_add, he, gammaHalf_prod ((((k+1)/2 : ℕ) : ℝ) + m) (by positivity) (k/2)]
  field_simp

theorem factorial_prod (n : ℕ) : (n ! : ℝ) = ∏ j ∈ Finset.Icc 1 n, (j : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_Icc_succ_top (by omega), mul_comm]

/-- Theorem 1(2)(c), product formula and strict inequalities for the limiting price. -/
theorem fixed_weight_price (k : ℕ) :
    (∀ m : ℕ, ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m =
      1 / ((k / 2)! : ℝ) *
        ∏ j ∈ Finset.Icc 1 (k / 2), ((((k + 1) / 2 : ℕ) : ℝ) + m + j - 1 / 2)) ∧
    (k ≤ 1 → ∀ m : ℕ, ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m = 1) ∧
    (2 ≤ k → (∀ m : ℕ, 1 < ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m) ∧
      StrictMono fun m : ℕ => ((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m) := by
  refine ⟨price_product k, ?_, ?_⟩
  · intro hk m
    rw [price_product, show k / 2 = 0 by omega]
    simp
  intro hk
  have hl : (1 : ℝ) ≤ (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (k+1)/2 by omega)
  have hn : (Finset.Icc 1 (k / 2)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hpos : ∀ j ∈ Finset.Icc 1 (k / 2), (0 : ℝ) < j :=
    fun j hj => by exact_mod_cast (Finset.mem_Icc.mp hj).1
  constructor
  · intro m
    rw [price_product, one_div, ← div_eq_inv_mul, one_lt_div (by positivity), factorial_prod]
    exact Finset.prod_lt_prod_of_nonempty₀ hpos (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) m]) hn
  · intro m n hmn
    dsimp only
    rw [price_product, price_product]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    refine Finset.prod_lt_prod_of_nonempty₀ (fun j hj => ?_) (fun j _ => ?_) hn
    · linarith [hpos j hj, Nat.cast_nonneg (α := ℝ) m]
    · linarith [(Nat.cast_lt (α := ℝ)).mpr hmn]

end SpectralPhaseTransitionGeneralizedHermiteLaw
