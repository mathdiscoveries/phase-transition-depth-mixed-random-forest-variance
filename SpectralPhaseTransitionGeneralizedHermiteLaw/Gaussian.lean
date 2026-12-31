/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.Gamma
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Price

/-!
# Polynomial moments for the Gaussian weight
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem integrable_gaussian_pow (n : ℕ) :
    Integrable (fun x : ℝ => x^n * Real.exp (-x^2/2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := n)
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Real.rpow_natCast, show ∀ x : ℝ, -(1/2) * x^2 = -x^2/2 from fun x => by ring] using h

theorem integrable_gaussian_poly (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-x^2/2)) := by
  simp_rw [eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ => (integrable_gaussian_pow i).const_mul _

theorem gaussian_even_moment (n : ℕ) :
    ∫ x : ℝ, x^(2*n) * Real.exp (-x^2/2) =
      (2:ℝ)^(1/2:ℝ) * 2^n * Real.Gamma (n+1/2) := by
  have he := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ↑(2*n)) (b := 1/2)
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2*n)]) (by norm_num)
  simp only [Real.rpow_natCast, Real.rpow_two,
    show ∀ x : ℝ, -(1/2) * x^2 = -x^2/2 from fun x => by ring] at he
  have ha := integral_comp_abs (f := fun x : ℝ => x^(2*n) * Real.exp (-x^2/2))
  simp only [pow_mul, sq_abs] at ha
  simp only [pow_mul]
  rw [ha]
  simp only [pow_mul] at he
  rw [he]
  push_cast
  rw [show -((2:ℝ)*n+1)/2 = -(1/2 + n) by ring, Real.rpow_neg (by norm_num),
    one_div (2:ℝ), Real.inv_rpow (by norm_num), inv_inv, Real.rpow_add (by norm_num),
    Real.rpow_natCast, show ((2:ℝ)*n+1)/2 = n + 2⁻¹ by ring]
  ring

theorem gaussian_odd_moment {n : ℕ} (hn : Odd n) :
    ∫ x : ℝ, x^n * Real.exp (-x^2/2) = 0 := by
  have he := integral_neg_eq_self (fun x : ℝ => x^n * Real.exp (-x^2/2)) (μ := volume)
  simp only [hn.neg_pow, neg_sq, neg_mul, integral_neg] at he
  linarith

end SpectralPhaseTransitionGeneralizedHermiteLaw
