/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CornerNorm

/-!
# Bounds on the transfer integrand at fixed output
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- The density cutoff makes the squared transfer kernel integrable in the cut variable
after removing input values close to the endpoints. -/
theorem central_left {x c : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c)
    (f : ℝ → ℂ) (t : ℝ) :
    ∫⁻ v in Set.Ioo x 1,
      ‖(v:ℂ)^(-(1/2)+Complex.I*t:ℂ) * (Set.Icc c (1-c)).indicator f (x/v)‖ₑ ^ 2 ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ y, ‖f y‖ₑ^2 ∂unitMeasure := by
  have ha : Set.InjOn (fun v : ℝ => x/v) (Set.Ioo x 1) := by
    intro v hv w hw he
    have h := (div_eq_div_iff (hx.1.trans hv.1).ne' (hx.1.trans hw.1).ne').mp he
    exact (mul_left_cancel₀ hx.1.ne' h).symm
  have hb : (fun v : ℝ => x/v) '' Set.Ioo x 1 ⊆ Set.Ioo 0 1 := by
    rintro _ ⟨v,hv,rfl⟩
    have hp := hx.1.trans hv.1
    exact ⟨div_pos hx.1 hp,(div_lt_one hp).mpr hv.1⟩
  have hd (v) (hv : v ∈ Set.Ioo x 1) :
      HasDerivWithinAt (fun w => x/w) (-x/v^2) (Set.Ioo x 1) v := by
    convert ((hasDerivAt_const v x).div (hasDerivAt_id v) (hx.1.trans hv.1).ne').hasDerivWithinAt using 1 <;> first | rfl | simp
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd ha
    (fun y => ‖f y‖ₑ^2)
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono' (Measure.restrict_mono hb le_rfl)
    (le_refl (fun y => ‖f y‖ₑ ^ 2))) (ENNReal.ofReal c⁻¹))
  rw [he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hp := hx.1.trans hv.1
  rw [enorm_mul,mul_pow,enorm_cpow_sq hp]
  by_cases h : x/v ∈ Set.Icc c (1-c)
  · rw [Set.indicator_of_mem h,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have := hx.1
    rw [neg_div,abs_neg,abs_of_pos (by positivity : 0 < x/v^2)]
    have h' := (le_div_iff₀ hp).mp h.1
    field_simp
    linarith
  · simp only [Set.indicator_of_notMem h,enorm_zero,zero_pow two_ne_zero,mul_zero,zero_le]

theorem central_right {x c : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c)
    (f : ℝ → ℂ) (t : ℝ) :
    ∫⁻ v in Set.Ioo 0 x,
      ‖((1-v:ℝ):ℂ)^(-(1/2)+Complex.I*t:ℂ) *
        (Set.Icc c (1-c)).indicator f ((x-v)/(1-v))‖ₑ ^ 2 ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ y, ‖f y‖ₑ^2 ∂unitMeasure := by
  have ha : Set.InjOn (fun v : ℝ => (x-v)/(1-v)) (Set.Ioo 0 x) := by
    intro v hv w hw he
    have h := (div_eq_div_iff (sub_pos.mpr (hv.2.trans hx.2)).ne'
      (sub_pos.mpr (hw.2.trans hx.2)).ne').mp he
    apply mul_left_cancel₀ (sub_pos.mpr hx.2).ne'
    linarith
  have hb : (fun v : ℝ => (x-v)/(1-v)) '' Set.Ioo 0 x ⊆ Set.Ioo 0 1 := by
    rintro _ ⟨v,hv,rfl⟩
    have hp := sub_pos.mpr (hv.2.trans hx.2)
    exact ⟨div_pos (sub_pos.mpr hv.2) hp,(div_lt_one hp).mpr (by linarith [hx.2])⟩
  have hd (v) (hv : v ∈ Set.Ioo 0 x) :
      HasDerivWithinAt (fun w => (x-w)/(1-w)) (-(1-x)/(1-v)^2) (Set.Ioo 0 x) v := by
    have h := (((hasDerivAt_id v).const_sub x).div ((hasDerivAt_id v).const_sub 1)
      (sub_pos.mpr (hv.2.trans hx.2)).ne').hasDerivWithinAt (s := Set.Ioo 0 x)
    convert h using 1
    · rfl
    dsimp
    ring
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd ha
    (fun y => ‖f y‖ₑ^2)
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono' (Measure.restrict_mono hb le_rfl)
    (le_refl (fun y => ‖f y‖ₑ ^ 2))) (ENNReal.ofReal c⁻¹))
  rw [he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hp := sub_pos.mpr (hv.2.trans hx.2)
  rw [enorm_mul,mul_pow,enorm_cpow_sq hp]
  by_cases h : (x-v)/(1-v) ∈ Set.Icc c (1-c)
  · rw [Set.indicator_of_mem h,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hp' := sub_pos.mpr hx.2
    rw [neg_div,abs_neg,abs_of_pos (by positivity : 0 < (1-x)/(1-v)^2)]
    have h' := (div_le_iff₀ hp).mp h.2
    field_simp
    linarith
  · simp only [Set.indicator_of_notMem h,enorm_zero,zero_pow two_ne_zero,mul_zero,zero_le]

end SpectralPhaseTransitionGeneralizedHermiteLaw
