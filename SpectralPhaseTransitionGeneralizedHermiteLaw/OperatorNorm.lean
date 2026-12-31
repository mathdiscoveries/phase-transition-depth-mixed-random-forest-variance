/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ShiftEnergy

/-!
# Sharp mass bounds for the strip and frequency operators
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Cauchy–Schwarz in the cut variable, followed by the single-cut energy identity. -/
theorem average_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {F : X → ℝ → ℂ}
    (hm : Measurable (Function.uncurry F)) {g h : Lp ℂ 2 μ}
    (hg : g =ᵐ[μ] fun x => ∫ a, F x a ∂ν)
    (he : ∀ᵐ a ∂ν, ∫⁻ x, ‖F x a‖ₑ ^ 2 ∂μ = 2 * ‖h‖ₑ ^ 2) :
    ‖g‖ ≤ √2 * (ν Set.univ).toReal * ‖h‖ := by
  have hsq : ‖g‖ₑ ^ 2 ≤ ν Set.univ * (2 * ‖h‖ₑ ^ 2 * ν Set.univ) := by
    rw [← lintegral_norm_sq, ← lintegral_const, ← lintegral_congr_ae he,
      ← lintegral_lintegral_swap (hm.enorm.pow_const 2).aemeasurable,
      ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
    apply lintegral_mono_ae
    filter_upwards [hg] with x hx
    rw [hx]
    have hf : AEMeasurable (fun a => ‖F x a‖ₑ) ν :=
      (hm.comp measurable_prodMk_left).enorm.aemeasurable
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hf
    have h3 := pow_le_pow_left' h1 2
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one, mul_pow] at h3
    have h4 : ∀ y : ℝ≥0∞, (y ^ (1 / (2 : ℝ))) ^ 2 = y := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [h4, h4] at h3
    refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
    simpa using h3
  have hreal := ENNReal.toReal_mono (by finiteness) hsq
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    toReal_enorm] at hreal
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

theorem branch_joint (t : ℝ) (h : Lp ℂ 2 unitMeasure) :
    Measurable (Function.uncurry (branchValue t h)) := by
  have hh := (Lp.stronglyMeasurable h).measurable
  unfold Function.uncurry branchValue
  exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (by fun_prop) measurable_const).add
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const)

theorem transfer_norm_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Set.Ioo 0 1)ᶜ = 0) (t : ℝ) :
    ‖transferOp t ν‖ ≤ √2 * (ν Set.univ).toReal := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply average_bound (branch_joint t h) (transferOp_spec hν t h).2
  filter_upwards [ae_mem_unit hν] with a ha
  have he := weighted_branch t ha h (fun _ => 1) measurable_const
  simp only [one_mul, one_add_one_eq_two] at he
  rw [he, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_norm_sq]

theorem strip_norm_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Set.Ioo 0 1)ᶜ = 0) :
    ‖stripOp ν‖ ≤ √2 * (ν Set.univ).toReal := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hm : Measurable (Function.uncurry (stripValue h)) := by
    have hh := (Lp.stronglyMeasurable h).measurable
    unfold Function.uncurry stripValue
    exact (Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)
      (by fun_prop) measurable_const).add
      (Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
        (by fun_prop) measurable_const)
  apply average_bound hm (stripOp_spec hν h).2
  filter_upwards [ae_mem_unit hν] with a ha
  have hd : Measure.dirac a (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
  have he : (fun x => stripValue h x a) =ᵐ[stripMeasure] stripOp (Measure.dirac a) h := by
    simpa only [integral_dirac] using (stripOp_spec hd h).2.symm
  have hn := shift_norm ha h
  rw [shiftV, smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, div_eq_iff (by positivity), mul_comm ‖h‖] at hn
  rw [lintegral_congr_ae (he.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hx),
    lintegral_norm_sq, ← ofReal_norm, hn, ENNReal.ofReal_mul (by positivity), mul_pow,
    ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity), ENNReal.ofReal_ofNat,
    ofReal_norm]

end SpectralPhaseTransitionGeneralizedHermiteLaw
