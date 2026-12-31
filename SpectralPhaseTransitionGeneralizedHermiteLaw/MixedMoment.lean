/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Scattering

/-!
# Averaging vertical moments for a probability law
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem prob_power {ν : Measure ℝ} [IsProbabilityMeasure ν] {q : ℝ} (hq : 1 < q)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, f v ∂ν)^q ≤ ∫⁻ v, f v ^ q ∂ν := by
  have ht := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent hq)
    hf.aemeasurable (aemeasurable_const (b:=(1:ℝ≥0∞)))
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_one,measure_univ] at ht
  have hp := zero_lt_one.trans hq
  exact (ENNReal.rpow_le_rpow ht hp.le).trans_eq (by
    rw [← ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one])

/-- Moment of order twice the exponent for the vertical norm. -/
noncomputable def vMoment (q : ℝ) (h : Lp ℂ 2 stripMeasure) :=
  ∫⁻ x, verticalSq h x ^ q ∂unitMeasure

theorem vMoment_smul (q : ℝ) (hq : 0 < q) (c : ℂ) (h : Lp ℂ 2 stripMeasure) :
    vMoment q (c • h) = (‖c‖ₑ^2)^q * vMoment q h := by
  have he := Lp.coeFn_smul c h
  unfold stripMeasure at he
  unfold vMoment
  rw [← lintegral_const_mul _ ((measurable_verticalSq h).pow_const q)]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  congr 1
  unfold verticalSq
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr_ae
  filter_upwards [hx] with s hs
  erw [hs,Pi.smul_apply,smul_eq_mul,enorm_mul,mul_pow]
  rfl

theorem vMoment_dirac {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (h : Lp ℂ 2 stripMeasure)
    {q : ℝ} (hq : 0 < q) :
    vMoment q (stripOp (Measure.dirac v) h) =
      ENNReal.ofReal (v^(1-q) + (1-v)^(1-q)) * vMoment q h := by
  have he := vMoment_smul q hq ((√2:ℂ)) (shiftV v h)
  rw [show (√2:ℂ) • shiftV v h = stripOp (Measure.dirac v) h by
    rw [shiftV,smul_apply,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),
      Complex.ofReal_one,one_smul]] at he
  have hl (x : ℝ) (hx : 0 < x) :
      (2:ℝ)^q * (x * (2⁻¹ * x⁻¹)^q) = x^(1-q) := by
    rw [mul_left_comm,← Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,
      mul_inv_cancel₀ (by norm_num),one_mul,Real.inv_rpow hx.le,Real.rpow_sub hx,Real.rpow_one,
      div_eq_mul_inv]
  have hr := sub_pos.mpr hv.2
  have hp := hv.1
  rw [he,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity),Real.sq_sqrt (by norm_num),
    ENNReal.ofReal_rpow_of_pos (by norm_num)]
  unfold vMoment
  rw [shift_moment hv h hq,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    mul_add,hl v hp,hl (1-v) hr]

/-- Vertical squared norm of a single branch before taking equivalence classes. -/
noncomputable def rawEnergy (g : Lp ℂ 2 stripMeasure) (x v : ℝ) :=
  ∫⁻ s, ‖stripValue g (x,s) v‖ₑ ^ 2

theorem measurable_rawEnergy (g : Lp ℂ 2 stripMeasure) :
    Measurable (Function.uncurry (rawEnergy g)) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => stripValue g (p.1.1,p.2) p.1.2) := by
    have hg := (Lp.stronglyMeasurable g).measurable
    unfold stripValue
    dsimp only
    exact (Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)) (by fun_prop) measurable_const).add
      (Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst)
        (measurable_fst.comp measurable_fst)) (by fun_prop) measurable_const)
  exact (hm.enorm.pow_const 2).lintegral_prod_right'

theorem vertical_average {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (g : Lp ℂ 2 stripMeasure) :
    ∀ᵐ x ∂unitMeasure, verticalSq (stripOp ν g) x ≤ ∫⁻ v, rawEnergy g x v ∂ν := by
  have he := (stripOp_spec (ae_iff.mp hν) g).2
  unfold stripMeasure at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  have hm : Measurable fun p : ℝ × ℝ => stripValue g (x,p.1) p.2 := by
    have hg := (Lp.stronglyMeasurable g).measurable
    unfold stripValue
    exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (by fun_prop) measurable_const).add
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const) (by fun_prop) measurable_const)
  unfold rawEnergy verticalSq
  rw [← lintegral_lintegral_swap (hm.enorm.pow_const 2).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hx] with s hs
  erw [hs]
  refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
  have ht := prob_power (ν:=ν) (q:=2) (by norm_num)
    (f:=fun v => ‖stripValue g (x,s) v‖ₑ) (hm.comp measurable_prodMk_left).enorm
  simpa using! ht

theorem rawEnergy_dirac {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (g : Lp ℂ 2 stripMeasure) :
    (fun x => rawEnergy g x v) =ᵐ[unitMeasure] verticalSq (stripOp (Measure.dirac v) g) := by
  have hd : Measure.dirac v (Set.Ioo 0 1)ᶜ = 0 := by simp [hv]
  have he := (stripOp_spec hd g).2
  unfold stripMeasure at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  unfold rawEnergy verticalSq
  apply lintegral_congr_ae
  filter_upwards [hx] with s hs
  erw [hs,integral_dirac]
  rfl

theorem average_jensen {ν : Measure ℝ} [IsProbabilityMeasure ν] {q : ℝ} (hq : 1 < q)
    (F : ℝ → ℝ → ℝ≥0∞) (hm : Measurable (Function.uncurry F))
    (G : ℝ → ℝ≥0∞) (hG : ∀ᵐ x ∂unitMeasure, G x ≤ ∫⁻ v, F x v ∂ν) :
    (∫⁻ x, G x ^ q ∂unitMeasure) ≤ ∫⁻ v, ∫⁻ x, F x v ^ q ∂unitMeasure ∂ν := by
  refine le_trans ?_ (lintegral_lintegral_swap (μ:=unitMeasure) (ν:=ν)
    (f:=fun x v => F x v ^ q) (hm.pow_const q).aemeasurable).le
  apply lintegral_mono_ae
  filter_upwards [hG] with x hx
  have hfx : Measurable (F x) := hm.comp (show Measurable (fun v : ℝ => (x,v)) by fun_prop)
  exact (ENNReal.rpow_le_rpow hx (zero_lt_one.trans hq).le).trans (prob_power (ν:=ν) hq hfx)

theorem rawEnergy_moment {v q : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (hq : 0 < q)
    (g : Lp ℂ 2 stripMeasure) :
    (∫⁻ x, rawEnergy g x v ^ q ∂unitMeasure) =
      ENNReal.ofReal (v^(1-q)+(1-v)^(1-q)) * vMoment q g := by
  refine Eq.trans ?_ (vMoment_dirac hv g hq)
  unfold vMoment
  apply lintegral_congr_ae
  filter_upwards [rawEnergy_dirac hv g] with x hx
  exact congrArg (fun t : ℝ≥0∞ => t ^ q) hx

theorem moment_average {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (g : Lp ℂ 2 stripMeasure) {q : ℝ} (hq : 1 < q) :
    vMoment q (stripOp ν g) ≤
      (∫⁻ v, ENNReal.ofReal (v^(1-q)+(1-v)^(1-q)) ∂ν) * vMoment q g := by
  have hf : Measurable fun v : ℝ => ENNReal.ofReal (v^(1-q)+(1-v)^(1-q)) := by fun_prop
  refine (average_jensen hq (rawEnergy g) (measurable_rawEnergy g)
    (verticalSq (stripOp ν g)) (vertical_average hν g)).trans_eq ?_
  refine Eq.trans ?_ (lintegral_mul_const (vMoment q g) hf)
  apply lintegral_congr_ae
  filter_upwards [hν] with v hv
  exact rawEnergy_moment hv (zero_lt_one.trans hq) g

end SpectralPhaseTransitionGeneralizedHermiteLaw
