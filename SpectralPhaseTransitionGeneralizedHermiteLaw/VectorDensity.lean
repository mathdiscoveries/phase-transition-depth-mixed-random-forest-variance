/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Density
public import SpectralPhaseTransitionGeneralizedHermiteLaw.LocalVector
public import SpectralPhaseTransitionGeneralizedHermiteLaw.TruncatedTest

/-!
# Identifying the normalized eigenvector at the origin with the stationary density
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure

theorem equal_of_real_tests (u v : E)
    (he : ∀ f : ℝ → ℝ, Measurable f → ∀ C, (∀ x, |f x| ≤ C) →
      ∫ x, (f x:ℂ) * u x ∂unitMeasure = ∫ x, (f x:ℂ) * v x ∂unitMeasure) :
    u = v := by
  apply Lp.ext
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two) ?_
  intro s hs _
  have hx (w : E) : ∫ x in s, w x ∂unitMeasure =
      ∫ x, Complex.ofReal (s.indicator (1 : ℝ → ℝ) x) * w x ∂unitMeasure := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ s <;> simp [h]
  rw [hx u,hx v]
  exact he _ (measurable_one.indicator hs) 1 (fun x => by by_cases h : x ∈ s <;> simp [h])

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem stationary_eigenvector (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    {μ : Measure ℝ} (hμ : IsStationary ν μ) (h : E)
    (hh : ∀ f : ℝ → ℝ, Measurable f → ∀ C, (∀ x, |f x| ≤ C) →
      ∫ x, (f x:ℂ) * h x ∂unitMeasure = ↑(∫ x, f x ∂μ)) :
    spatialMass h = 1 ∧ transferOp 0 ν h = (growthFactor ν:ℂ) • h := by
  have := hμ.1
  constructor
  · rw [spatialMass_apply]
    simpa using hh (fun _ => 1) measurable_const 1 (by simp)
  apply equal_of_real_tests
  intro f hf C hc
  rw [complex_transfer_test hν h hf hc,hh _ (measurable_pullTest hf) _ (pullTest_bound hν hc),
    ← stationary_test hν hμ hf hc,Complex.ofReal_mul,← hh f hf C hc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (growthFactor ν:ℂ) h] with x hx
  rw [hx,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem localVector_zero (hν : ν (Set.Ioo 0 1) = 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    localVector ν 0 =ᵐ[unitMeasure] fun x => (statDensity ν x:ℂ) := by
  have ha := ae_unit_of_prob hν
  have hμ := (tilted_law_setup ν hν).2.2.2.2.2.2.2.1
  have := hμ.1
  obtain ⟨r,hr,he⟩ := stationary_represent ha hμ hs
  have hr' : MemLp (fun x => (r x:ℂ)) 2 unitMeasure := by
    have hmeas : AEStronglyMeasurable r unitMeasure := hr.aestronglyMeasurable
    exact MemLp.mono hr (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas)
      (Eventually.of_forall fun x => by simp)
  let w := hr'.toLp _
  have hw : w =ᵐ[unitMeasure] fun x => (r x:ℂ) := hr'.coeFn_toLp
  have htest : ∀ f : ℝ → ℝ, Measurable f → ∀ C, (∀ x, |f x| ≤ C) →
      ∫ x, (f x:ℂ) * w x ∂unitMeasure = ↑(∫ x, f x ∂stationaryLaw ν) := by
    intro f hf C hc
    rw [he f hf ⟨C,hc⟩,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx,Complex.ofReal_mul]
  obtain ⟨hw1,hew⟩ := stationary_eigenvector ha hμ w htest
  obtain ⟨hz,hs'⟩ := (vector_region ha hs).self_of_nhds
  obtain ⟨hv1,hev⟩ := vector_equations ha 0 hz hs'
  rw [massFactor_zero ha] at hev
  have hm : spatialMass (localVector ν 0 - w) = 0 := by rw [map_sub,hv1,hw1,sub_self]
  have hA : 1 < ‖(growthFactor ν:ℂ)‖ := by rwa [massFactor_zero ha] at hz
  have hv := mass_detects ha 0 hA (h := localVector ν 0 - w)
    (by rw [map_sub,hev,hew,smul_sub]) ((spatialMass_apply _).symm.trans hm)
  rw [sub_eq_zero.mp hv]
  refine hw.trans ?_
  exact (represented_density hr he).2.symm.mono fun x hx => congrArg Complex.ofReal hx

theorem localVector_norm (hν : ν (Set.Ioo 0 1) = 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    ‖localVector ν 0‖ ^ 2 = densitySq ν := by
  rw [← norm_square_integral,densitySq]
  apply integral_congr_ae
  filter_upwards [localVector_zero hν hs] with x hx
  rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]



/-- The mass functional also rules out generalized eigenvectors of higher order. -/
theorem mass_simple (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ)
    (hz : 1 < ‖massFactor ν t‖) (hs : singularRadius ν < ‖massFactor ν t‖ₑ)
    (n : ℕ) (h : E)
    (he : ((transferOp t ν - massFactor ν t • 1) ^ n) h = 0) :
    h = spatialMass h • localVector ν t := by
  induction n generalizing h with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at he
    simp [he]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at he
    have hh := ih _ he
    rw [sub_apply,smul_apply,
      one_apply_eq_self,map_sub,map_smul,spatialMass_transfer hν,
      smul_eq_mul,sub_self,zero_smul,sub_eq_zero] at hh
    obtain ⟨h1,hev⟩ := vector_equations hν t hz hs
    apply sub_eq_zero.mp
    apply mass_detects hν t hz
    · rw [map_sub,hh,map_smul,hev,smul_sub,smul_comm (spatialMass h)]
    rw [← spatialMass_apply,map_sub,map_smul,h1,smul_eq_mul,mul_one,sub_self]


end SpectralPhaseTransitionGeneralizedHermiteLaw
