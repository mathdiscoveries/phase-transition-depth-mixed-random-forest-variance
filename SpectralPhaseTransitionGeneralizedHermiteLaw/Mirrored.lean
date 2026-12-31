/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MirrorBound
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Congr
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Singular radii for mirrored mixtures and the explicit uniform-density example
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem singular_mirror_mix (a ε : ℝ) {g : ℝ → ℝ} (hg : IsUnitDensity g) :
    (mixLaw ε (mirrorLaw a) g).singularPart volume = ENNReal.ofReal ε • mirrorLaw a := by
  have := densityLaw_prob hg
  have := mirrorLaw_prob a
  have hsing : ENNReal.ofReal ε • mirrorLaw a ⟂ₘ (volume : Measure ℝ) :=
    (((mutuallySingular_dirac _ _).add_left (mutuallySingular_dirac _ _)).smul _).smul _
  have hac : ENNReal.ofReal (1-ε) • densityLaw g ≪ (volume : Measure ℝ) :=
    ((withDensity_absolutelyContinuous unitMeasure _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).smul_left _
  rw [mixLaw, Measure.singularPart_add, Measure.singularPart_eq_self.mpr hsing,
    Measure.singularPart_eq_zero_of_ac hac, add_zero]

theorem mirror_mix_support {a ε : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsUnitDensity g) :
    mixLaw ε (mirrorLaw a) g (Set.Ioo 0 1) = 1 ∧ 0 < acMass (mixLaw ε (mirrorLaw a) g) := by
  have := mirrorLaw_prob a
  have := mixLaw_prob (κ := mirrorLaw a) hε hg
  constructor
  · rw [← prob_compl_eq_zero_iff measurableSet_Ioo, mixLaw, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      show mirrorLaw a (Set.Ioo 0 1)ᶜ = 0 from mem_ae_iff.mp (mirrorLaw_ae ha),
      show densityLaw g (Set.Ioo 0 1)ᶜ = 0 from mem_ae_iff.mp (densityLaw_ae g)]
    simp
  · let ν := mixLaw ε (mirrorLaw a) g
    have he := congrArg (fun μ : Measure ℝ => μ Set.univ) (Measure.singularPart_add_rnDeriv ν volume)
    change (ν.singularPart volume + volume.withDensity (ν.rnDeriv volume)) Set.univ = ν Set.univ at he
    rw [show ν Set.univ = 1 from measure_univ, Measure.add_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at he
    dsimp only [ν] at he
    rw [ singular_mirror_mix a ε hg, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one] at he
    by_contra! hn
    have hz : acMass ν = 0 := nonpos_iff_eq_zero.mp hn
    unfold acMass at hz
    rw [hz, add_zero] at he
    exact (ENNReal.ofReal_lt_one.mpr hε.2).ne he

theorem transferOp_scale {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ioo 0 1)ᶜ = 0)
    (t : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    transferOp t (ENNReal.ofReal c • m) = (c : ℂ) • transferOp t m := by
  have hs : (ENNReal.ofReal c • m) (Set.Ioo 0 1)ᶜ = 0 := by simp [hm]
  have : IsFiniteMeasure (ENNReal.ofReal c • m) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  ext h
  filter_upwards [(transferOp_spec hs t h).2, (transferOp_spec hm t h).2,
    Lp.coeFn_smul (c : ℂ) (transferOp t m h)] with x hx hy hz
  rw [hx, smul_apply, hz, Pi.smul_apply, hy, integral_smul_measure,
    ENNReal.toReal_ofReal hc, Complex.coe_smul]

theorem mirror_radius_le {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 3)
    (hε : 0 ≤ ε) {g : ℝ → ℝ} (hg : IsUnitDensity g) :
    singularRadius (mixLaw ε (mirrorLaw a) g) ≤ ENNReal.ofReal (ε * √((5 + 2 * √2) / 4)) := by
  have := mirrorLaw_prob a
  have hm := mirrorLaw_ae (a := a) ⟨ha, by linarith⟩
  rw [singularRadius, singular_mirror_mix a ε hg, transferOp_scale (mem_ae_iff.mp hm) _ hε]
  have : Nontrivial (Lp ℂ 2 unitMeasure) := ⟨⟨_, _, unitOne_ne_zero⟩⟩
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  change ‖z‖ₑ ≤ _
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine (spectrum.norm_le_norm_of_mem hz).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (mirror_norm_le ha ha') hε

theorem mirror_gap {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 3)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IsUnitDensity g)
    (h : ε * √((5 + 2 * √2) / 4) < growthFactor (mixLaw ε (mirrorLaw a) g)) :
    singularRadius (mixLaw ε (mirrorLaw a) g) <
      ENNReal.ofReal (growthFactor (mixLaw ε (mirrorLaw a) g)) :=
  (mirror_radius_le ha ha' hε.1.le hg).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by have := hε.1; positivity) h)).mpr h)

theorem growthFactor_unit : growthFactor unitMeasure = 4 / 3 := by
  have hi : ∫ x in (0 : ℝ)..1, √x = 2 / 3 := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  unfold growthFactor unitMeasure
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_comp_sub_left
      (f := Real.sqrt), sub_self, sub_zero, hi]
  norm_num

theorem growthFactor_mirror (a : ℝ) : growthFactor (mirrorLaw a) = √a + √(1-a) := by
  rw [growthFactor, mirrorLaw, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac, sub_sub_cancel]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

theorem mirror_strict : √((5 + 2 * √2) / 4) < √2 := by
  have h : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

theorem mirror_brackets :
    99 / 100 * √((5 + 2 * √2) / 4) < 99 / 100 * ((1 + √2) / √3) + 1 / 75 ∧
    99 / 100 * ((1 + √2) / √3) + 1 / 75 < 99 * √2 / 100 := by
  have h2 : 1.4142 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2' : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3 : 1.7320 < √3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3' : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h4 : √((5 + 2 * √2) / 4) < 1.399 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have h5 : 1.393 < (1 + √2) / √3 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have h6 : (1 + √2) / √3 < 1.395 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  constructor <;> linarith

/-- Theorem 1(3), the uniform-density witness at mirrored thirds with singular mass 99/100. -/
theorem explicit_law_beyond_singular_mass :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      ν = mixLaw (99 / 100) (mirrorLaw (1 / 3)) (fun _ => 1) ∧
      ν (Set.Ioo 0 1) = 1 ∧ 0 < acMass ν ∧
      singularRadius ν ≤ ENNReal.ofReal (99 / 100 * √((5 + 2 * √2) / 4)) ∧
      99 / 100 * √((5 + 2 * √2) / 4) < growthFactor ν ∧
      growthFactor ν = 99 / 100 * ((1 + √2) / √3) + 1 / 75 ∧
      growthFactor ν < 99 * √2 / 100 ∧
      √2 * (ν.singularPart volume (Set.Ioo 0 1)).toReal = 99 * √2 / 100 := by
  have hg : IsUnitDensity fun _ => 1 := ⟨integrable_const _, Eventually.of_forall fun _ => zero_le_one,
    by simp⟩
  have he : 99 / 100 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ha : 1 / 3 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have := mirrorLaw_prob (1/3)
  have hm := mirror_mix_support ha he hg
  refine ⟨_, mixLaw_prob (κ := mirrorLaw (1/3)) he hg, rfl, hm.1, hm.2,
    mirror_radius_le ha.1 le_rfl he.1.le hg, ?_⟩
  have hid : √(1/3) + √(1-1/3) = (1 + √2) / √3 := by
    rw [show (1 : ℝ) - 1/3 = 2/3 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_div (by norm_num), Real.sqrt_one, add_div]
  have hA : growthFactor (mixLaw (99/100) (mirrorLaw (1/3)) fun _ => 1) =
      99 / 100 * ((1 + √2) / √3) + 1 / 75 := by
    rw [growthFactor_mixLaw he (mirrorLaw_ae ha) hg, growthFactor_mirror, hid,
      show densityLaw (fun _ => 1) = unitMeasure by simp [densityLaw], growthFactor_unit]
    ring
  rw [hA]
  refine ⟨mirror_brackets.1, rfl, mirror_brackets.2, ?_⟩
  rw [singular_mirror_mix _ _ hg, Measure.smul_apply, smul_eq_mul,
    (prob_compl_eq_zero_iff measurableSet_Ioo).mp (mem_ae_iff.mp (mirrorLaw_ae ha)),
    mul_one, ENNReal.toReal_ofReal he.1.le]
  ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
