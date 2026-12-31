/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Continuity
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Domination

/-!
# Vertical section estimates for the strip action
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsFiniteMeasure ν]
  {g : Lp ℂ 2 stripMeasure} {h : Lp ℂ 2 unitMeasure}

/-- The real part of the scalar function dominates the vertical norm. -/
def SectionBound (g : Lp ℂ 2 stripMeasure) (h : Lp ℂ 2 unitMeasure) : Prop :=
  ∀ᵐ x ∂unitMeasure, 0 ≤ (h x).re ∧ verticalSq g x ≤ ENNReal.ofReal (h x).re ^ 2

theorem SectionBound.norm_le (hd : SectionBound g h) : ‖g‖ ≤ ‖h‖ := by
  have he : ‖g‖ₑ ^ 2 ≤ ‖h‖ₑ ^ 2 := by
    rw [← integral_verticalSq,← lintegral_norm_sq]
    refine lintegral_mono_ae ?_
    filter_upwards [hd] with x hx
    rw [← ofReal_norm]
    exact hx.2.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)) 2)
  have h' := ENNReal.toReal_mono (by finiteness) he
  simp only [ENNReal.toReal_pow,toReal_enorm] at h'
  exact le_of_sq_le_sq h' (norm_nonneg _)

theorem vertical_finite (g : Lp ℂ 2 stripMeasure) :
    ∀ᵐ x ∂unitMeasure, verticalSq g x < ∞ :=
  ae_lt_top (measurable_verticalSq g) (by rw [integral_verticalSq]; finiteness)

theorem section_average (g : Lp ℂ 2 stripMeasure) {x : ℝ} (hx : verticalSq g x < ∞)
    {F : ℝ → ℝ → ℂ} (hm : Measurable (Function.uncurry F))
    (he : ∀ᵐ s : ℝ, g (x,s) = ∫ v, F s v ∂ν)
    {w : ℝ → ℝ} (hi : Integrable w ν) (hw : ∀ᵐ v ∂ν, 0 ≤ w v)
    (hb : ∀ᵐ v ∂ν, ∫⁻ s, ‖F s v‖ₑ ^ 2 ≤ ENNReal.ofReal (w v) ^ 2) :
    verticalSq g x ≤ ENNReal.ofReal (∫ v, w v ∂ν) ^ 2 := by
  let f := fun s => g (x,s)
  have hf : Measurable f := (Lp.stronglyMeasurable g).measurable.comp measurable_prodMk_left
  have ht : MemLp f 2 volume := by
    rw [memLp_iff,eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    simpa [verticalSq,f] using hx
  have hnorm := average_norm_lintegral hm (ht.coeFn_toLp.trans he) hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi hw] at hnorm
  have heq : verticalSq g x = ‖ht.toLp f‖ₑ ^ 2 := by
    rw [← lintegral_norm_sq]
    exact lintegral_congr_ae (ht.coeFn_toLp.symm.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) h)
  exact heq.le.trans (pow_le_pow_left' hnorm 2)

/-- Transport a measurable full-measure condition down each active branch. -/
theorem valid_branches (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    {P : ℝ → Prop} (hm : MeasurableSet {x | P x}) (hp : ∀ᵐ x ∂unitMeasure, P x) :
    ∀ᵐ x ∂unitMeasure, ∀ᵐ v ∂ν, (x < v → P (x/v)) ∧ (v < x → P ((x-v)/(1-v))) := by
  classical
  let f := {x | P x}ᶜ.indicator (fun _ => (1:ℂ))
  have he : f =ᵐ[unitMeasure] fun _ => 0 := hp.mono fun x hx =>
    Set.indicator_of_notMem (not_not.mpr hx) _
  have ht (x) (hx : f x = 0) : P x := by
    by_contra hn
    rw [show f x = 1 from Set.indicator_of_mem (s:={x | P x}ᶜ) hn _] at hx
    exact one_ne_zero hx
  filter_upwards [branchValue_congr (ae_iff.mp hν) 0 (measurable_const.indicator hm.compl)
    measurable_const he] with x hx
  filter_upwards [hν,hx] with v hv heq
  constructor
  · intro h
    simp only [branchValue,h,h.not_gt,ite_true,ite_false,add_zero,mul_zero] at heq
    exact ht _ ((mul_eq_zero.mp heq).resolve_left (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr hv.1.ne'))))
  · intro h
    simp only [branchValue,h,h.not_gt,ite_true,ite_false,zero_add,mul_zero] at heq
    exact ht _ ((mul_eq_zero.mp heq).resolve_left (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hv.2).ne'))))

end SpectralPhaseTransitionGeneralizedHermiteLaw
