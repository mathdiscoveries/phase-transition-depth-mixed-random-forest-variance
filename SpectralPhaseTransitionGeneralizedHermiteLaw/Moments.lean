/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Stationary
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Covariance

/-!
# Tilted expectations, the affine fixed point and its driving moments
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem tilted_expectation {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) (G : ℝ × ℝ → ℝ) (hG : Measurable G)
    (hb : ∃ c, ∀ p, |G p| ≤ c) :
    ∫ p, G p ∂tiltedLaw ν = (growthFactor ν)⁻¹ *
      ∫ v, (√v * G (0, v) + √(1 - v) * G (v, 1 - v)) ∂ν := by
  obtain ⟨c,hc⟩ := hb
  have hw (w : ℝ → ℝ) (f : ℝ → ℝ × ℝ) (hm : Measurable w) (hf : Measurable f)
      (hi : Integrable w ν) (hn : ∀ v, 0 ≤ w v) :
      Integrable G ((ν.withDensity fun v => ENNReal.ofReal (w v)).map f) ∧
      Integrable (fun v => w v * G (f v)) ν ∧
      ∫ p, G p ∂(ν.withDensity fun v => ENNReal.ofReal (w v)).map f =
        ∫ v, w v * G (f v) ∂ν := by
    have hfin : IsFiniteMeasure (ν.withDensity fun v => ENNReal.ofReal (w v)) :=
      isFiniteMeasure_withDensity (by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
        exact ENNReal.ofReal_ne_top)
    have hbound : Integrable (fun v => G (f v)) (ν.withDensity fun v => ENNReal.ofReal (w v)) :=
      Integrable.of_bound (C := c) (hG.comp hf).aestronglyMeasurable (Eventually.of_forall fun _ => hc _)
    refine ⟨Integrable.of_bound (C := c) hG.aestronglyMeasurable (Eventually.of_forall hc), ?_, ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hbound
      simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)] using hbound
    · rw [integral_map hf.aemeasurable hG.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)]
  obtain ⟨ha, hi, he⟩ := hw _ (fun v => (0,v)) (by fun_prop) (by fun_prop)
    (integrable_sqrt_left hν) (fun _ => Real.sqrt_nonneg _)
  obtain ⟨hb, hj, hf⟩ := hw _ (fun v => (v,1-v)) (by fun_prop) (by fun_prop)
    (integrable_sqrt_right hν) (fun _ => Real.sqrt_nonneg _)
  have hA := one_lt_growthFactor hν
  rw [tiltedLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_add_measure ha hb, he, hf, integral_add hi hj]

/-- Lemma 1.1 for a probability law concentrated on the open unit interval. The determinant
and positivity assertions in the final implication exclude the deterministic midpoint. -/
theorem tilted_law_setup (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1) :
    (1 < growthFactor ν ∧ growthFactor ν ≤ √2) ∧
    IsProbabilityMeasure (tiltedLaw ν) ∧ tiltedLaw ν (Set.Ico 0 1 ×ˢ Set.Ioo 0 1) = 1 ∧
    (∀ G : ℝ × ℝ → ℝ, Measurable G → (∃ c, ∀ p, |G p| ≤ c) →
      ∫ p, G p ∂tiltedLaw ν =
        (growthFactor ν)⁻¹ * ∫ v, (√v * G (0, v) + √(1 - v) * G (v, 1 - v)) ∂ν) ∧
    MemLp (fun p : ℝ × ℝ => -Real.log p.2) 2 (tiltedLaw ν) ∧ 0 < meanLog ν ∧
    (∃! μ' : Measure ℝ, IsStationary ν μ') ∧ IsStationary ν (stationaryLaw ν) ∧
    (ν ≠ Measure.dirac (1 / 2) →
      0 < varLog ν ∧ 0 < gapConst ν ∧
      ∀ (d : ℕ) [NeZero d],
        (covMatrix d ν).det =
            varLog ν / d * ((varLog ν + meanLog ν ^ 2) / d) ^ (d - 1) ∧
          0 < (covMatrix d ν).det) := by
  have h := ae_unit_of_prob hν
  have ht := isProbabilityMeasure_tiltedLaw h
  obtain ⟨μ, hμ⟩ := stationary_exists h
  have hA := one_lt_growthFactor h
  have hlog := meanLog_pos h
  refine ⟨⟨hA, growthFactor_le h⟩, ht, ?_, tilted_expectation h, memLp_log h, hlog,
    ⟨μ, hμ, fun _ he => stationary_unique h he hμ⟩, ?_, ?_⟩
  · rw [← prob_compl_eq_zero_iff (measurableSet_Ico.prod measurableSet_Ioo)]
    apply mem_ae_iff.mp
    filter_upwards [ae_tiltedLaw h] with p hp
    exact ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2.2]⟩, hp.2.1, hp.2.2.1⟩
  · rwa [stationaryLaw_eq h hμ]
  · intro hn
    have hv := varLog_pos h hn
    have hd (d : ℕ) [NeZero d] : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
    have ha : 0 < growthFactor ν - 1 := sub_pos.mpr hA
    have ha' : 0 < growthFactor ν := zero_lt_one.trans hA
    refine ⟨hv, by unfold gapConst; positivity, fun d _ => ⟨covariance_det h d, ?_⟩⟩
    rw [covariance_det h]
    have hd0 := hd d
    positivity

end SpectralPhaseTransitionGeneralizedHermiteLaw
