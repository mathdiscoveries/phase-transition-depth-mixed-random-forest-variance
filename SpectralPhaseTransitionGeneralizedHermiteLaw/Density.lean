/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import SpectralPhaseTransitionGeneralizedHermiteLaw.StationaryTest

/-!
# The stationary density under the spectral gap
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem represented_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ → ℝ}
    (hr : MemLp r 2 unitMeasure)
    (he : ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂μ = ∫ x, f x * r x ∂unitMeasure) :
    μ = unitMeasure.withDensity (fun x => ENNReal.ofReal ((μ.rnDeriv volume x).toReal)) ∧
    (fun x => (μ.rnDeriv volume x).toReal) =ᵐ[unitMeasure] r := by
  have hi (s : Set ℝ) (hs : MeasurableSet s) : μ.real s = ∫ x in s, r x ∂unitMeasure := by
    have hh := he (s.indicator 1) (measurable_one.indicator hs)
      ⟨1,fun x => by by_cases h : x ∈ s <;> simp [h]⟩
    rw [integral_indicator_one hs] at hh
    rw [hh, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ s <;> simp [h]
  have ha : μ ≪ unitMeasure := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    have hh := hi s hs
    rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure,measureReal_def,
      ENNReal.toReal_eq_zero_iff] at hh
    exact hh.resolve_right (measure_ne_top _ _)
  have hv : μ ≪ volume := ha.trans Measure.absolutelyContinuous_restrict
  have hm := Measure.restrict_eq_self_of_ae_mem (ae_unit_mem.filter_mono ha.ae_le)
  have hh : μ = unitMeasure.withDensity (μ.rnDeriv volume) := by
    rw [unitMeasure, ← restrict_withDensity measurableSet_Ioo, Measure.withDensity_rnDeriv_eq _ _ hv, hm]
  constructor
  · refine hh.trans (withDensity_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (μ.rnDeriv_ne_top volume)] with x hx
    exact (ENNReal.ofReal_toReal hx).symm
  · have hi' : Integrable (fun x => (μ.rnDeriv volume x).toReal) unitMeasure :=
      Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ _)
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hi'.integrableOn)
      (fun _ _ _ => (hr.integrable one_le_two).integrableOn)
    intro s hs _
    rw [← hi s hs,unitMeasure,Measure.restrict_restrict hs,
      Measure.setIntegral_toReal_rnDeriv_eq_withDensity,Measure.withDensity_rnDeriv_eq _ _ hv]
    rw [measureReal_def,measureReal_def,← Measure.restrict_apply hs,hm]

theorem stationary_density_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ → ℝ}
    (hr : MemLp r 2 unitMeasure)
    (he : ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂μ = ∫ x, f x * r x ∂unitMeasure) :
    1 ≤ ∫ x, r x ^ 2 ∂unitMeasure := by
  have hi : ∫ x, r x ∂unitMeasure = 1 := by
    simpa using (he (fun _ => 1) measurable_const ⟨1,by simp⟩).symm
  have h := (norm_integral_le_integral_norm (μ := unitMeasure) r).trans (real_mean_le_sqrt hr)
  rw [hi,norm_one] at h
  nlinarith [Real.sq_sqrt (integral_nonneg (μ := unitMeasure) (fun x => sq_nonneg (r x)))]

/-- In the gap phase, the stationary law has a square-integrable Lebesgue density of
squared norm at least one, and the split law differs from the midpoint atom. -/
theorem gap_stationary_density (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    ν ≠ Measure.dirac (1 / 2) ∧
    stationaryLaw ν = unitMeasure.withDensity (fun x => ENNReal.ofReal (statDensity ν x)) ∧
    MemLp (statDensity ν) 2 unitMeasure ∧ 1 ≤ densitySq ν := by
  have hs' := (tilted_law_setup ν hν).2.2.2.2.2.2.2.1
  have := hs'.1
  obtain ⟨r,hr,he⟩ := stationary_represent (ae_unit_of_prob hν) hs' hs
  obtain ⟨hμ,hρ⟩ := represented_density hr he
  refine ⟨?_, hμ, hr.ae_eq hρ.symm, ?_⟩
  · intro hx
    subst ν
    have hz := (mutuallySingular_dirac (1/2:ℝ) (volume : Measure ℝ)).rnDeriv_ae_eq_zero
    rw [acMass,lintegral_congr_ae hz] at hf
    simp at hf
  · refine (stationary_density_sq hr he).trans_eq (integral_congr_ae ?_)
    exact hρ.symm.mono fun x hx => congrArg (· ^ 2) hx

end SpectralPhaseTransitionGeneralizedHermiteLaw
