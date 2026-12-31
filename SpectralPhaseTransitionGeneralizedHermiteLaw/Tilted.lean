/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Operators
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The tilted law and the stationary law

Bounds for the growth factor, integrals against the tilted law, uniqueness of the stationary law, and the
values for one atom.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem one_le_sqrt_add {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) : 1 ≤ √v + √(1 - v) := by
  have h1 := Real.sq_sqrt hv.1.le
  have h2 := Real.sq_sqrt (sub_nonneg.2 hv.2.le)
  nlinarith [Real.sqrt_nonneg v, Real.sqrt_nonneg (1 - v),
    mul_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg (1 - v))]

theorem sqrt_add_le {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) : √v + √(1 - v) ≤ √2 := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := Real.sq_sqrt hv.1
  have h2 := Real.sq_sqrt (sub_nonneg.2 hv.2)
  nlinarith [sq_nonneg (√v - √(1 - v))]

theorem integrable_sqrt_left {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun v => √v) ν := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (hν.mono fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith [hv.2]⟩

theorem integrable_sqrt_right {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) : Integrable (fun v => √(1 - v)) ν := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (hν.mono fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith [hv.1]⟩

theorem ae_unit_of_prob {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1) :
    ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff measurableSet_Ioo).2 hν

theorem one_le_growthFactor {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) : 1 ≤ growthFactor ν := by
  have h := integral_mono_ae (integrable_const (μ := ν) (1 : ℝ))
    ((integrable_sqrt_left hν).add (integrable_sqrt_right hν)) (hν.mono fun v hv => one_le_sqrt_add hv)
  simpa [growthFactor] using h

theorem growthFactor_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) : growthFactor ν ≤ √2 := by
  have h := integral_mono_ae ((integrable_sqrt_left hν).add (integrable_sqrt_right hν))
    (integrable_const (μ := ν) (√2)) (hν.mono fun v hv => sqrt_add_le ⟨hv.1.le, hv.2.le⟩)
  simpa [growthFactor] using h

theorem lintegral_tiltedLaw (ν : Measure ℝ) [SFinite ν] {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂tiltedLaw ν = ENNReal.ofReal (growthFactor ν)⁻¹ *
      (∫⁻ v, ENNReal.ofReal √v * F (0, v) ∂ν + ∫⁻ v, ENNReal.ofReal √(1 - v) * F (v, 1 - v) ∂ν) := by
  unfold tiltedLaw
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_map hF (by fun_prop),
    lintegral_map hF (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rfl

theorem isProbabilityMeasure_tiltedLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) : IsProbabilityMeasure (tiltedLaw ν) := by
  have hA := one_le_growthFactor hν
  refine ⟨?_⟩
  have h := lintegral_tiltedLaw ν (F := fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at h
  rw [h, ← lintegral_add_left (by fun_prop)]
  have h2 : ∀ v : ℝ, ENNReal.ofReal √v + ENNReal.ofReal √(1 - v) = ENNReal.ofReal (√v + √(1 - v)) :=
    fun v => (ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).symm
  simp_rw [h2]
  have h3 : ∫⁻ v, ENNReal.ofReal (√v + √(1 - v)) ∂ν = ENNReal.ofReal (growthFactor ν) :=
    (ofReal_integral_eq_lintegral_ofReal
      ((integrable_sqrt_left hν).add (integrable_sqrt_right hν))
      (Eventually.of_forall fun v => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
  rw [h3, ← ENNReal.ofReal_mul (inv_nonneg.2 (zero_le_one.trans hA)), inv_mul_cancel₀ (by linarith),
    ENNReal.ofReal_one]

theorem ae_tiltedLaw {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ p ∂tiltedLaw ν, 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1 := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_const).inter
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)))
  rw [ae_iff]
  change tiltedLaw ν {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1}ᶜ = 0
  have hF : Measurable ({p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1}ᶜ.indicator
    (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hS.compl
  rw [← lintegral_indicator_one hS.compl, lintegral_tiltedLaw ν hF]
  have h1 : ∫⁻ v, ENNReal.ofReal √v * ({p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
      p.1 + p.2 ≤ 1}ᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (0, v) ∂ν = 0 := by
    rw [lintegral_eq_zero_iff' (by fun_prop)]
    filter_upwards [hν] with v hv
    rw [Set.indicator_of_notMem]
    · simp
    · simpa using ⟨hv.1, hv.2, hv.2.le⟩
  have h2 : ∫⁻ v, ENNReal.ofReal √(1 - v) * ({p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
      p.1 + p.2 ≤ 1}ᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (v, 1 - v) ∂ν = 0 := by
    rw [lintegral_eq_zero_iff' (by fun_prop)]
    filter_upwards [hν] with v hv
    rw [Set.indicator_of_notMem]
    · simp
    · simpa using ⟨hv.1.le, hv.2, hv.1⟩
  rw [h1, h2]
  simp

theorem mean_length_lt_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun p : ℝ × ℝ => p.2) (tiltedLaw ν) ∧ 0 ≤ ∫ p, p.2 ∂tiltedLaw ν ∧
      ∫ p, p.2 ∂tiltedLaw ν < 1 := by
  have := isProbabilityMeasure_tiltedLaw hν
  have hae := ae_tiltedLaw hν
  have hint : Integrable (fun p : ℝ × ℝ => p.2) (tiltedLaw ν) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_pos hp.2.1]; exact hp.2.2.1.le
  refine ⟨hint, integral_nonneg_of_ae (hae.mono fun p hp => hp.2.1.le), ?_⟩
  have h1 : 0 < ∫ p, (1 - p.2) ∂tiltedLaw ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun p hp => sub_nonneg.2 hp.2.2.1.le)
      ((integrable_const 1).sub hint)]
    have : tiltedLaw ν (Function.support fun p : ℝ × ℝ => 1 - p.2) = 1 := by
      rw [prob_compl_eq_zero_iff₀ ?_ |>.symm]
      · have hae' : ∀ᵐ p ∂tiltedLaw ν, p ∈ Function.support fun p : ℝ × ℝ => 1 - p.2 :=
          hae.mono fun p hp => (sub_pos.2 hp.2.2.1).ne'
        exact mem_ae_iff.1 hae'
      · exact (measurableSet_support (by fun_prop)).nullMeasurableSet
    rw [this]; exact one_pos
  rw [integral_sub (integrable_const 1) hint] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- Two stationary laws give nearly the same integral to a Lipschitz function: the error contracts by the
mean length at every use of the fixed-point equation. -/
theorem stationary_lipschitz {ν μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) (h₁ : IsStationary ν μ₁) (h₂ : IsStationary ν μ₂) (n : ℕ) :
    ∀ (K : ℝ) (f : ℝ → ℝ), 0 ≤ K → Continuous f → (∀ x, |f x| ≤ 1) → (∀ x y, |f x - f y| ≤ K * |x - y|) →
      |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤ K * (∫ p, p.2 ∂tiltedLaw ν) ^ n := by
  have hp₁ := h₁.1
  have hp₂ := h₂.1
  have hT := isProbabilityMeasure_tiltedLaw hν
  have hbd : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ), Continuous f → (∀ x, |f x| ≤ 1) →
      Integrable f μ := fun μ _ f hf hb =>
    Integrable.of_bound (C := 1) hf.aestronglyMeasurable (Eventually.of_forall hb)
  induction n with
  | zero =>
    intro K f hK hf hb hL
    have hin : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], μ (Set.Icc 0 1) = 1 →
        ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := fun {μ} _ h => by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff measurableSet_Icc).2 h
    have hpt : ∀ᵐ y ∂μ₂, |∫ x, f x ∂μ₁ - f y| ≤ K := by
      filter_upwards [hin h₂.2.1] with y hy
      have : ∫ x, f x ∂μ₁ - f y = ∫ x, (f x - f y) ∂μ₁ := by
        rw [integral_sub (hbd μ₁ f hf hb) (integrable_const _)]; simp
      rw [this]
      have h := norm_integral_le_of_norm_le_const (μ := μ₁) (f := fun x => f x - f y) (C := K)
        ((hin h₁.2.1).mono fun x hx => (hL x y).trans (mul_le_of_le_one_right hK
          (abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)))
      simpa using h
    have : ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ = ∫ y, (∫ x, f x ∂μ₁ - f y) ∂μ₂ := by
      rw [integral_sub (integrable_const _) (hbd μ₂ f hf hb)]; simp
    rw [this, pow_zero, mul_one, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (hpt.mono fun y hy => (Real.norm_eq_abs _).le.trans hy)).trans_eq ?_
    simp
  | succ n ih =>
    intro K f hK hf hb hL
    have hstep : ∀ {μ : Measure ℝ}, IsStationary ν μ →
        ∫ x, f x ∂μ = ∫ p, ∫ x, f (p.1 + p.2 * x) ∂μ ∂tiltedLaw ν := fun {μ} h => by
      have := h.1
      conv_lhs => rw [← h.2.2]
      rw [integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod]
      exact Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun _ => hb _)
    have hint : ∀ {μ : Measure ℝ}, IsStationary ν μ →
        Integrable (fun p : ℝ × ℝ => ∫ x, f (p.1 + p.2 * x) ∂μ) (tiltedLaw ν) := fun {μ} h => by
      have := h.1
      have h0 : Integrable (fun q : (ℝ × ℝ) × ℝ => f (q.1.1 + q.1.2 * q.2)) ((tiltedLaw ν).prod μ) :=
        Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun _ => hb _)
      exact h0.integral_prod_left
    rw [hstep h₁, hstep h₂, ← integral_sub (hint h₁) (hint h₂)]
    have hmean := mean_length_lt_one hν
    calc |∫ p, (∫ x, f (p.1 + p.2 * x) ∂μ₁ - ∫ x, f (p.1 + p.2 * x) ∂μ₂) ∂tiltedLaw ν|
        ≤ ∫ p, K * (∫ p, p.2 ∂tiltedLaw ν) ^ n * p.2 ∂tiltedLaw ν := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hmean.1.const_mul _) ((ae_tiltedLaw hν).mono fun p hp => ?_)
          have h := ih (K * p.2) (fun x => f (p.1 + p.2 * x)) (mul_nonneg hK hp.2.1.le) (by fun_prop)
            (fun x => hb _) fun x y => by
              refine (hL _ _).trans (le_of_eq ?_)
              rw [show p.1 + p.2 * x - (p.1 + p.2 * y) = p.2 * (x - y) by ring, abs_mul,
                abs_of_pos hp.2.1, mul_assoc]
          rw [Real.norm_eq_abs]
          refine h.trans (le_of_eq (by ring))
      _ = K * (∫ p, p.2 ∂tiltedLaw ν) ^ (n + 1) := by rw [integral_const_mul]; ring

theorem stationary_unique {ν μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) (h₁ : IsStationary ν μ₁) (h₂ : IsStationary ν μ₂) :
    μ₁ = μ₂ := by
  have hp₁ := h₁.1
  have hp₂ := h₂.1
  obtain ⟨-, h0, h1⟩ := mean_length_lt_one hν
  have key : ∀ (K : ℝ) (f : ℝ → ℝ), 0 ≤ K → Continuous f → (∀ x, |f x| ≤ 1) →
      (∀ x y, |f x - f y| ≤ K * |x - y|) → ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := fun K f hK hf hb hL => by
    have hlim : Tendsto (fun n : ℕ => K * (∫ p, p.2 ∂tiltedLaw ν) ^ n) atTop (𝓝 (K * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul K
    rw [mul_zero] at hlim
    have := ge_of_tendsto' hlim fun n => stationary_lipschitz hν h₁ h₂ n K f hK hf hb hL
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hsplit : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], charFun μ t =
      ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) + ((∫ x, Real.sin (t * x) ∂μ : ℝ) : ℂ) * Complex.I := by
    intro μ _
    have hc : Integrable (fun x => Real.cos (t * x)) μ :=
      Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun x => Real.abs_cos_le_one _)
    have hs : Integrable (fun x => Real.sin (t * x)) μ :=
      Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun x => Real.abs_sin_le_one _)
    rw [charFun_apply_real, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add hc.ofReal (hs.ofReal.mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [Complex.exp_mul_I]
    push_cast
    rfl
  rw [hsplit μ₁, hsplit μ₂,
    key |t| (fun x => Real.cos (t * x)) (abs_nonneg t) (by fun_prop) (fun x => Real.abs_cos_le_one _)
      (fun x y => by
        refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
        rw [← mul_sub, abs_mul]),
    key |t| (fun x => Real.sin (t * x)) (abs_nonneg t) (by fun_prop) (fun x => Real.abs_sin_le_one _)
      (fun x y => by
        refine (Real.abs_sin_sub_sin_le _ _).trans (le_of_eq ?_)
        rw [← mul_sub, abs_mul])]

theorem stationaryLaw_eq {ν μ' : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) (h : IsStationary ν μ') : stationaryLaw ν = μ' := by
  have hex : ∃ μ', IsStationary ν μ' := ⟨μ', h⟩
  unfold stationaryLaw
  rw [dite_eq_left hex]
  exact stationary_unique hν hex.choose_spec h

/-! ## One atom -/

theorem growthFactor_dirac (a : ℝ) : growthFactor (Measure.dirac a) = √a + √(1 - a) := by
  simp [growthFactor]

theorem tiltedLaw_dirac (a : ℝ) : tiltedLaw (Measure.dirac a) =
    ENNReal.ofReal (√a + √(1 - a))⁻¹ • (ENNReal.ofReal √a • Measure.dirac ((0 : ℝ), a) +
      ENNReal.ofReal √(1 - a) • Measure.dirac (a, 1 - a)) := by
  unfold tiltedLaw
  rw [growthFactor_dirac, dirac_withDensity, dirac_withDensity, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' (f := fun v : ℝ => ((0 : ℝ), v)) (by fun_prop),
    Measure.map_dirac' (f := fun v : ℝ => (v, 1 - v)) (by fun_prop)] <;> fun_prop

theorem integral_tiltedLaw_dirac (a : ℝ) (G : ℝ × ℝ → ℝ) :
    ∫ p, G p ∂tiltedLaw (Measure.dirac a) =
      (√a + √(1 - a))⁻¹ * (√a * G (0, a) + √(1 - a) * G (a, 1 - a)) := by
  have hi : ∀ (c : ℝ) (q : ℝ × ℝ), Integrable G (ENNReal.ofReal c • Measure.dirac q) := fun c q =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [tiltedLaw_dirac, integral_smul_measure, integral_add_measure (hi _ _) (hi _ _),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]

theorem half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num

/-- For midpoint splits the stationary law is the uniform law. -/
theorem isStationary_half : IsStationary (Measure.dirac (1 / 2)) unitMeasure := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [unitMeasure, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_right.2 Set.Ioo_subset_Icc_self]
    simp
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hT := isProbabilityMeasure_tiltedLaw (ν := Measure.dirac (1 / 2 : ℝ))
    ((ae_dirac_iff measurableSet_Ioo).2 half_mem)
  rw [lintegral_map hF (by fun_prop), lintegral_prod _ (by fun_prop),
    lintegral_tiltedLaw _ (by fun_prop), lintegral_dirac, lintegral_dirac, growthFactor_dirac]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [h12]
  have hw : ENNReal.ofReal (√(1 / 2) + √(1 / 2))⁻¹ * ENNReal.ofReal √(1 / 2) = 2⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have : (√(1 / 2 : ℝ) + √(1 / 2))⁻¹ * √(1 / 2) = 2⁻¹ := by
      have : √(1 / 2 : ℝ) ≠ 0 := by positivity
      field_simp; norm_num
    rw [this, ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [← mul_add, ← mul_assoc, hw]
  have e1 := lintegral_branch (b := 0) (l := 1 / 2) le_rfl (by norm_num) (by norm_num)
    (fun u => F (0 + 1 / 2 * u))
    (k := fun x => if x ∈ Set.Ioo (0 : ℝ) (0 + 1 / 2) then 2 * F x else 0) (fun x _ => by
      split_ifs
      · congr 2
        · norm_num
        · ring
      · rfl)
  have e2 := lintegral_branch (b := 1 / 2) (l := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun u => F (1 / 2 + 1 / 2 * u))
    (k := fun x => if x ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + 1 / 2) then 2 * F x else 0) (fun x _ => by
      split_ifs
      · congr 2
        · norm_num
        · ring
      · rfl)
  have hm1 : Measurable fun x => if x ∈ Set.Ioo (0 : ℝ) (0 + 1 / 2) then 2 * F x else 0 :=
    Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  have hm2 : Measurable fun x => if x ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + 1 / 2) then 2 * F x else 0 :=
    Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  rw [← e1, ← e2, ← lintegral_add_left hm1, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ x ∂unitMeasure, x ≠ 1 / 2 := by
    unfold unitMeasure
    exact ae_restrict_of_ae (Measure.ae_ne volume (1 / 2 : ℝ))
  filter_upwards [ae_unit_mem, hne] with x hx hx2
  have hinv : (2⁻¹ : ℝ≥0∞) * (2 * F x) = F x := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rcases lt_or_gt_of_ne hx2 with h | h
  · have h1 : x ∈ Set.Ioo (0 : ℝ) (0 + 1 / 2) := ⟨hx.1, by linarith⟩
    have h2 : x ∉ Set.Ioo (1 / 2 : ℝ) (1 / 2 + 1 / 2) := fun h' => by linarith [h'.1]
    rw [ite_eq_left h1, ite_eq_right h2, add_zero, hinv]
  · have h1 : x ∉ Set.Ioo (0 : ℝ) (0 + 1 / 2) := fun h' => by linarith [h'.2]
    have h2 : x ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + 1 / 2) := ⟨h, by linarith [hx.2]⟩
    rw [ite_eq_right h1, ite_eq_left h2, zero_add, hinv]

end SpectralPhaseTransitionGeneralizedHermiteLaw
