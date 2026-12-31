/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Tilted

/-!
# Growth factors for convex mixtures and the critical weight for a single atom
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem densityLaw_prob {g : ℝ → ℝ} (hg : IsUnitDensity g) :
    IsProbabilityMeasure (densityLaw g) := by
  constructor
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg.1 hg.2.1, hg.2.2, ENNReal.ofReal_one]

theorem densityLaw_ae (g : ℝ → ℝ) : ∀ᵐ v ∂densityLaw g, v ∈ Set.Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous unitMeasure _).ae_le ae_unit_mem

theorem mixLaw_prob {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {g : ℝ → ℝ} (hg : IsUnitDensity g) : IsProbabilityMeasure (mixLaw ε κ g) := by
  have := densityLaw_prob hg
  constructor
  rw [mixLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hε.1.le (sub_nonneg.mpr hε.2.le)]
  simp

theorem growthFactor_mixLaw {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {κ : Measure ℝ} [IsFiniteMeasure κ] (hκ : ∀ᵐ v ∂κ, v ∈ Set.Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : IsUnitDensity g) :
    growthFactor (mixLaw ε κ g) = ε * growthFactor κ + (1 - ε) * growthFactor (densityLaw g) := by
  have := densityLaw_prob hg
  have hd := densityLaw_ae g
  unfold growthFactor mixLaw
  refine (integral_add_measure
    (((integrable_sqrt_left hκ).add (integrable_sqrt_right hκ)).smul_measure ENNReal.ofReal_ne_top)
    (((integrable_sqrt_left hd).add (integrable_sqrt_right hd)).smul_measure ENNReal.ofReal_ne_top)).trans ?_
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hε.1.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2.le), smul_eq_mul, smul_eq_mul]
  rfl

theorem one_lt_growthFactor {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) : 1 < growthFactor ν := by
  have h : ∀ᵐ v ∂ν, 0 < √v + √(1 - v) - 1 := by
    filter_upwards [hν] with v hv
    nlinarith [one_le_sqrt_add hv, Real.sq_sqrt hv.1.le, Real.sq_sqrt (sub_nonneg.mpr hv.2.le),
      mul_pos (Real.sqrt_pos.mpr hv.1) (Real.sqrt_pos.mpr (sub_pos.mpr hv.2))]
  have hi : Integrable (fun v => √v + √(1-v)) ν := (integrable_sqrt_left hν).add (integrable_sqrt_right hν)
  have hpos : 0 < ∫ v, √v + √(1 - v) - 1 ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (h.mono fun _ hv => hv.le) (hi.sub (integrable_const _))]
    suffices ν Set.univ ≤ ν (Function.support fun v : ℝ => √v + √(1 - v) - 1) by
      exact lt_of_lt_of_le (by simp : 0 < ν Set.univ) this
    apply measure_mono_ae
    filter_upwards [h] with v hv _
    exact hv.ne'
  rw [integral_sub hi (integrable_const _)] at hpos
  simpa [growthFactor] using hpos

/-- The strict form of the upper bound will also be used for the pure shift. -/
theorem sqrt_add_lt {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hne : a ≠ 1 / 2) :
    √a + √(1 - a) < √2 := by
  have h1 := Real.sq_sqrt ha.1.le
  have h2 := Real.sq_sqrt (sub_nonneg.mpr ha.2.le)
  have hne' : √a - √(1 - a) ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at h1
    apply hne
    linarith
  exact (Real.lt_sqrt (by positivity)).mpr (by nlinarith [sq_pos_of_ne_zero hne'])

/-- Theorem 2, threshold equivalence for a single atom and any probability density. -/
theorem supercritical_iff (a ε : ℝ) (g : ℝ → ℝ) (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hg : IsUnitDensity g) :
    growthFactor (mixLaw ε (Measure.dirac a) g) < √2 * ε ↔ a ≠ 1 / 2 ∧ criticalWeight a g < ε := by
  have := densityLaw_prob hg
  have hpos := one_le_growthFactor (densityLaw_ae g)
  have hle := sqrt_add_le (v := a) ⟨ha.1.le, ha.2.le⟩
  have hd : 0 < growthFactor (densityLaw g) + √2 - √a - √(1 - a) := by linarith
  rw [growthFactor_mixLaw hε ((ae_dirac_iff measurableSet_Ioo).mpr ha) hg, growthFactor_dirac,
    criticalWeight, div_lt_iff₀ hd]
  constructor
  · intro h
    refine ⟨?_, by linarith⟩
    rintro rfl
    have he : √(1 / 2) + √(1 - 1 / 2) = √2 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num), Real.sq_sqrt two_pos.le,
        Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 / 2)]
    rw [he] at h
    nlinarith [mul_pos (sub_pos.mpr hε.2) (zero_lt_one.trans_le hpos)]
  · rintro ⟨_, h⟩
    linarith

end SpectralPhaseTransitionGeneralizedHermiteLaw
