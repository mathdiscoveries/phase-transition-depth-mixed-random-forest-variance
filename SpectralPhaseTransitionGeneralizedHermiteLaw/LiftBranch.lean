/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LogGap

/-!
# The split recursion in log coordinates with strict branch boundaries
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem gapWeight_shift {l : ℝ} (hl : 0 < l) (s : ℝ) :
    ENNReal.ofReal (√l)⁻¹ * ENNReal.ofReal (gapWeight (s + Real.log l)) =
    ENNReal.ofReal (gapWeight s) * ENNReal.ofReal l⁻¹ := by
  unfold gapWeight
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    show -(s + Real.log l)/2 = -s/2 + -(Real.log l/2) by ring,Real.exp_add,Real.exp_neg,
    show Real.exp (Real.log l/2) = √l by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hl]; congr 1; ring]
  have h := Real.sq_sqrt hl.le
  have hp := Real.sqrt_pos_of_pos hl
  congr 1
  field_simp
  rw [h]

theorem gapLift_branch {l : ℝ} (hl : 0 < l) (F : ℝ × ℝ → ℝ≥0∞) (x s b : ℝ) :
    ENNReal.ofReal (√l)⁻¹ * gapLift F ((x-b)/l,s + Real.log l) =
      if x + Real.exp (-s) < b+l then ENNReal.ofReal (gapWeight s) *
        (ENNReal.ofReal l⁻¹ * F ((x-b)/l,(x+Real.exp (-s)-b)/l)) else 0 := by
  have he : (x-b)/l + Real.exp (-(s + Real.log l)) = (x+Real.exp (-s)-b)/l := by
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log l),Real.exp_log hl]
    ring
  simp only [gapLift,he,div_lt_one hl,sub_lt_iff_lt_add',mul_ite,mul_zero]
  rw [← mul_assoc,gapWeight_shift hl,mul_assoc]

/-- Nonnegative branch formula on the whole strip. -/
noncomputable def stripStep (f : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) (v : ℝ) :=
  (if p.1 < v then ENNReal.ofReal (√v)⁻¹ * f (p.1/v,p.2 + Real.log v) else 0) +
  (if v < p.1 then ENNReal.ofReal (√(1-v))⁻¹ *
    f ((p.1-v)/(1-v),p.2 + Real.log (1-v)) else 0)

theorem stripStep_gapLift {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (F : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) :
    stripStep (gapLift F) p v = gapLift (fun z => pairStep F z v) p := by
  obtain ⟨x,s⟩ := p
  have hl := gapLift_branch hv.1 F x s 0
  simp only [sub_zero,zero_add] at hl
  have hr := gapLift_branch (sub_pos.mpr hv.2) F x s v
  rw [add_sub_cancel] at hr
  have h : x < x + Real.exp (-s) := lt_add_of_pos_right _ (Real.exp_pos _)
  simp only [stripStep,hl,hr]
  conv_rhs => unfold gapLift pairStep
  simp only [mul_add,mul_ite,mul_zero]
  split_ifs <;> first | rfl | simp_all only [and_self,true_and,add_zero,zero_add]
  all_goals exfalso; grind

theorem gapLift_succ {ν : Measure ℝ} (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (n : ℕ) (p : ℝ × ℝ) :
    gapLift (pairDepth ν (n+1)) p = ∫⁻ v, stripStep (gapLift (pairDepth ν n)) p v ∂ν := by
  refine Eq.trans ?_ (lintegral_congr_ae (hν.mono fun v hv => (stripStep_gapLift hv (pairDepth ν n) p).symm))
  simp only [gapLift,pairDepth]
  split_ifs
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · simp

end SpectralPhaseTransitionGeneralizedHermiteLaw
