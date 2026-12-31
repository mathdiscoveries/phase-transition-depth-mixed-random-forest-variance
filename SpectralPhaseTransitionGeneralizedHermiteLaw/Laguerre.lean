/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Price

/-!
# Finite differences for the Laguerre moment calculation
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Cancel the descending product against the gamma term from a Gaussian moment. -/
theorem gamma_descending (x : ℝ) (j : ℕ) (h : j < x) :
    (∏ i ∈ Finset.range j, (x-1-i)) * Real.Gamma (x-j) = Real.Gamma x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at h ⊢
    rw [Finset.prod_range_succ, mul_assoc, show x-1-j = x-(j+1:ℝ) by ring,
      ← Real.Gamma_add_one (by linarith : x-(j+1:ℝ) ≠ 0),
      show x-(j+1:ℝ)+1 = x-j by ring]
    exact ih (by linarith)

theorem gamma_rising (x : ℝ) (hx : 0 < x) (l : ℕ) :
    Real.Gamma (x+l) = Real.Gamma x * ∏ i ∈ Finset.range l, (x+i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]
    ring

/-- Coefficient of degree `2*s + b` with parity `b` and `t = m+b`. -/
noncomputable def lagCoeff (r t s : ℕ) : ℝ :=
  (-2)^r * (r ! : ℝ) * ((-1)^s * realChoose (r + (t - 1/2 : ℝ)) (r-s) / s !) * (1/2)^s

theorem lagCoeff_top (r t : ℕ) : lagCoeff r t r = 1 := by
  simp only [lagCoeff, realChoose, Nat.sub_self, Finset.range_zero, Finset.prod_empty,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have h : (r ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [← mul_pow, ← mul_pow]
  norm_num

theorem lagCoeff_gamma (r t s l : ℕ) (hs : s ≤ r) :
    lagCoeff r t s * ((2:ℝ)^(1/2:ℝ) * 2^(t+s+l) * Real.Gamma (↑(t+s+l) + 1/2)) =
      (2^(1/2:ℝ) * 2^(r+t+l) * Real.Gamma (t+r+1/2)) *
      ((-1:ℝ)^(r-s) * (r.choose s : ℝ) * ∏ i ∈ Finset.range l, ((t:ℝ)+1/2+s+i)) := by
  have h := gamma_descending ((t:ℝ)+r+1/2) (r-s) (by rw [Nat.cast_sub hs]; linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) t])
  rw [Nat.cast_sub hs, show (t:ℝ)+r+1/2-1 = r+(t-1/2:ℝ) by ring,
    show (t:ℝ)+r+1/2-(r-s:ℝ) = t+1/2+s by ring] at h
  have hf : (r ! : ℝ) = r.choose s * (s ! : ℝ) * ((r-s)! : ℝ) :=
    by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hs).symm
  have hp : (-2:ℝ)^r = (-1:ℝ)^(r-s) * (-1)^s * 2^r := by
    rw [← pow_add, Nat.sub_add_cancel hs, ← mul_pow]; norm_num
  rw [lagCoeff, realChoose, ← h, hf, hp, Nat.cast_add, Nat.cast_add,
    show (t:ℝ)+s+l+1/2 = t+1/2+s+l by ring, gamma_rising _ (by positivity) l,
    pow_add 2 (t+s), pow_add 2 t, pow_add 2 (r+t), pow_add 2 r]
  have hf₁ : (s ! : ℝ) ≠ 0 := by positivity
  have hf₂ : ((r-s)! : ℝ) ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [mul_comm s 2, pow_mul, neg_one_sq, one_pow, mul_one, mul_assoc, ← mul_pow]
  norm_num

theorem lagCoeff_sum (r t l : ℕ) (hl : l < r) :
    ∑ s ∈ Finset.range (r+1), lagCoeff r t s *
      ((2:ℝ)^(1/2:ℝ) * 2^(t+s+l) * Real.Gamma (↑(t+s+l) + 1/2)) = 0 := by
  let P : ℝ[X] := ∏ i ∈ Finset.range l, (X + C (i:ℝ))
  have hP : P.natDegree < r := by
    refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
    simpa only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using hl
  have he := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) ((t:ℝ)+1/2)
  rw [fwdDiff_iter_eq_sum_shift] at he
  simp only [P, eval_prod, eval_add, eval_X, eval_C, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, nsmul_eq_mul, mul_one,
    Pi.zero_apply] at he
  rw [← mul_zero (2^(1/2:ℝ) * 2^(r+t+l) * Real.Gamma (t+r+1/2)), ← he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => lagCoeff_gamma _ _ _ _ (Finset.mem_range_succ_iff.mp hs)

end SpectralPhaseTransitionGeneralizedHermiteLaw
