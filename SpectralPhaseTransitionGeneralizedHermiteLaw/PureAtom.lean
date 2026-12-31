/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Laplace
public import SpectralPhaseTransitionGeneralizedHermiteLaw.AngularAverage

/-!
# The pure-atom variance law for arbitrary polynomial shifts
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem sqrt_pow_half (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : x ^ ((n:ℝ)/2) = (√x)^n := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx,show (1/2:ℝ)*n = n/2 by ring]

theorem dimConst_succ (r : ℕ) :
    dimConst (r+1) = (2 * Real.pi)⁻¹ ^ r *
      (√(Real.pi * ((r:ℝ)+1)) ^ (r+1) / √Real.pi) := by
  rw [dimConst,sqrt_pow_half _ (by positivity),Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    sqrt_pow_half _ (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num,Real.sqrt_mul Real.pi_pos.le]
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have h : (2:ℝ)*Real.pi = (2*√Real.pi)*√Real.pi := by
    rw [mul_assoc,← sq,Real.sq_sqrt Real.pi_pos.le]
  rw [h,inv_pow,mul_pow (2*√Real.pi),mul_pow √Real.pi,pow_succ √Real.pi]
  field_simp

theorem atom_limit_succ (r : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (P : ℝ[X]) :
    Tendsto (fun D : ℕ =>
        forestVar (r+1) (Measure.dirac a) D P /
          (2 ^ D * (D : ℝ) ^ (-(((r+1:ℕ):ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst (r+1) * atomForm (r+1) P)) := by
  have ht := laplace_box (r:=r) (angleAverage P) (angleAverage_continuous P)
  rw [angleAverage_zero,mul_right_comm,← dimConst_succ] at ht
  refine ht.congr' (Eventually.of_forall fun D => ?_)
  dsimp only
  rw [← atom_integral_box ha, Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    neg_div,Real.rpow_neg (by positivity),sqrt_pow_half _ (by positivity)]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring
/-- For every interior deterministic cut and every positive dimension, overlaps at
any depths are cut independent. The normalized variance of every real depth
polynomial converges to the pure-atom circle form times the dimension constant. -/
theorem pure_atom_variance_law (d : ℕ) [NeZero d] (a : ℝ) (ha : a ∈ Set.Ioo 0 1) :
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ D₁ D₂ : ℕ,
      hsInner (forestOp d (Measure.dirac a) D₁) (forestOp d (Measure.dirac a) D₂) =
        hsInner (forestOp d (Measure.dirac b) D₁) (forestOp d (Measure.dirac b) D₂)) ∧
    ∀ P : ℝ[X], Tendsto (fun D : ℕ =>
        forestVar d (Measure.dirac a) D P / (2 ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * atomForm d P)) := by
  refine ⟨fun _ hb => pure_atom_independence d ha hb, fun P => ?_⟩
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r => exact atom_limit_succ r ha P

end SpectralPhaseTransitionGeneralizedHermiteLaw
