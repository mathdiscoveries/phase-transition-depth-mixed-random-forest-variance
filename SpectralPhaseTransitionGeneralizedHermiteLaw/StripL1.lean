/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Seed

/-!
# Absolute integrability for the strip recursion
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "S" => Lp ℂ 2 stripMeasure

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem stripValue_measurable (g : S) : Measurable (Function.uncurry (stripValue g)) := by
  have hg := (Lp.stronglyMeasurable g).measurable
  unfold Function.uncurry stripValue
  exact (Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)
    (by fun_prop) measurable_const).add
    (Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
      (by fun_prop) measurable_const)

theorem stripValue_lintegral (g : S) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    (∫⁻ p, ‖stripValue g p v‖ₑ ∂stripMeasure) =
      (ENNReal.ofReal √v + ENNReal.ofReal √(1-v)) * ∫⁻ p, ‖g p‖ₑ ∂stripMeasure := by
  let G := fun p => ‖g p‖ₑ
  have hg : Measurable G := (Lp.stronglyMeasurable g).measurable.enorm
  let f := fun b l (p : ℝ × ℝ) => if p.1 ∈ Set.Ioo b (b+l) then
    ENNReal.ofReal l⁻¹ * G ((p.1-b)/l,p.2 + Real.log l) else 0
  have hm (b l) : Measurable (f b l) := Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
    (measurable_const.mul (hg.comp (by fun_prop))) measurable_const
  have hi (b l : ℝ) (hb : 0 ≤ b) (hl : 0 < l) (hbl : b+l ≤ 1) :
      (∫⁻ p, f b l p ∂stripMeasure) = ∫⁻ p, G p ∂stripMeasure :=
    lintegral_strip_branch hb hl hbl (Real.log l) hg (hm b l) (fun _ _ _ => rfl)
  have he {l : ℝ} (hl : 0 < l) (z : ℂ) : ‖(((√l)⁻¹:ℝ):ℂ) * z‖ₑ =
      ENNReal.ofReal √l * (ENNReal.ofReal l⁻¹ * ‖z‖ₑ) := by
    rw [enorm_mul,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      ← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    have e : (√l)⁻¹ = √l * l⁻¹ := by field_simp; rw [Real.sq_sqrt hl.le]
    rw [e]
  rw [add_mul]
  -- Apply each branch change of variables separately.
  have hright := hi v (1-v) hv.1.le (sub_pos.mpr hv.2) (by linarith)
  conv_rhs =>
    arg 1
    arg 2
    rw [← hi 0 v le_rfl hv.1 (by linarith [hv.2])]
  conv_rhs =>
    arg 2
    arg 2
    rw [← hright]
  rw [← lintegral_const_mul _ (hm _ _),← lintegral_const_mul _ (hm _ _),
    ← lintegral_add_left (f := fun p => ENNReal.ofReal √v * f 0 v p) (measurable_const.mul (hm 0 v))]
  apply lintegral_congr_ae
  have hx : ∀ᵐ p ∂stripMeasure, p.1 ∈ Set.Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_unit_mem
  filter_upwards [hx] with p hp
  simp only [stripValue,f,Set.mem_Ioo,hp.1,hp.2,true_and,and_true,zero_add,sub_zero,add_sub_cancel]
  rcases lt_trichotomy p.1 v with h|h|h
  · simp only [h,not_lt_of_ge h.le,ite_true,ite_false,mul_zero,add_zero,he hv.1,G]
  · simp [h]
  · simp only [h,not_lt_of_ge h.le,ite_true,ite_false,mul_zero,zero_add,he (sub_pos.mpr hv.2),G]



theorem stripValue_integrable (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1)
    {g : S} (hg : Integrable g stripMeasure) :
    Integrable (Function.uncurry (stripValue g)) (stripMeasure.prod ν) := by
  have hm := stripValue_measurable g
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod_symm _ hm.enorm.aemeasurable]
  let B := ∫⁻ p, ‖g p‖ₑ ∂stripMeasure
  have hb : B < ∞ := hg.hasFiniteIntegral
  refine lt_of_le_of_lt (b := ∫⁻ _v, (1+1:ℝ≥0∞) * B ∂ν) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hν] with v hv
    change (∫⁻ p, ‖stripValue g p v‖ₑ ∂stripMeasure) ≤ _
    rw [stripValue_lintegral g hv]
    have h1 {r : ℝ} (hr : r ≤ 1) : ENNReal.ofReal r ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal hr
    exact mul_le_mul_left (add_le_add
      (h1 (Real.sqrt_le_one.mpr hv.2.le))
      (h1 (Real.sqrt_le_one.mpr (by linarith [hv.1])))) _
  · rw [lintegral_const]
    finiteness

theorem strip_integrable (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1)
    {g : S} (hg : Integrable g stripMeasure) :
    Integrable (stripOp ν g) stripMeasure := by
  exact (stripValue_integrable hν hg).integral_prod_left.congr
    (stripOp_spec (ae_iff.mp hν) g).2.symm



theorem gapSeed_integrable : Integrable gapSeed stripMeasure := by
  let F := fun s : ℝ => √2 * Real.exp ((-1/2)*s)
  have hi : Integrable ((Set.Ioi (0:ℝ)).indicator F) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (show (-1/2:ℝ) < 0 by norm_num) 0).const_mul _)
  refine Integrable.congr ((hi.comp_snd unitMeasure).mono
    measurable_seedFun.aestronglyMeasurable ?_) coeFn_gapSeed.symm
  refine Eventually.of_forall fun p => ?_
  unfold seedFun
  split_ifs with h
  · rw [Set.indicator_of_mem (show p.2 ∈ Set.Ioi (0:ℝ) from h.1),Complex.norm_real]
    unfold F
    rw [show -p.2 / 2 = -1/2 * p.2 by ring]
  · rw [norm_zero]
    exact norm_nonneg _

theorem iterate_integrable (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    Integrable (((stripOp ν)^n) gapSeed) stripMeasure := by
  induction n with
  | zero => simpa using gapSeed_integrable
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact strip_integrable hν ih


end SpectralPhaseTransitionGeneralizedHermiteLaw
