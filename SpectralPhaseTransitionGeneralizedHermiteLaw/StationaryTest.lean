/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Tests
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Residual

/-!
# The stationary law represented by a square-integrable function
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem integrable_test_re (h : Lp ℂ 2 unitMeasure) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hc : ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x * (h x).re) unitMeasure :=
  ((Lp.memLp h).integrable one_le_two).re.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hc)

theorem solution_test {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    {h : Lp ℂ 2 unitMeasure} {w : Lp ℝ 2 unitMeasure} {A : ℝ}
    (he : ∀ᵐ x ∂unitMeasure, A * (h x).re - (transferOp 0 m h x).re = w x)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ x, |f x| ≤ C) :
    A * (∫ x, f x * (h x).re ∂unitMeasure) =
      (∫ x, pullTest m f x * (h x).re ∂unitMeasure) + ∫ x, f x * w x ∂unitMeasure := by
  rw [← transfer_test hm h hf hc, ← sub_eq_iff_eq_add', ← integral_const_mul,
    ← integral_sub ((integrable_test_re h hf hc).const_mul _) (integrable_test_re _ hf hc)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [← hx]
  ring

/-- Solve the equation on the bounded-density part and compare the two actions on all tests. -/
theorem stationary_represent {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hμ : IsStationary ν μ)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    ∃ r : ℝ → ℝ, MemLp r 2 unitMeasure ∧ ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂μ = ∫ x, f x * r x ∂unitMeasure := by
  have := hμ.1
  obtain ⟨m,g,hmg,hu,M,hM,hg⟩ := cutoff_resolvent hν hs
  have hm' : m ≤ ν := by rw [hmg]; intro s; rw [Measure.add_apply]; exact le_self_add
  have hg' : g ≤ ν := by rw [hmg]; intro s; rw [Measure.add_apply]; exact le_add_self
  have := isFiniteMeasure_of_le ν hm'
  have := isFiniteMeasure_of_le ν hg'
  have hm := hν.filter_mono (ae_mono hm')
  have hg₀ := hν.filter_mono (ae_mono hg')
  have hr := growth_remainder hν hmg hu
  obtain ⟨w,hw⟩ := represent_smooth hν hμ hM hg hg₀
  obtain ⟨h,he⟩ := solve_shift hu w
  let r := fun x => (h x).re
  have hi : MemLp r 2 unitMeasure := by
    apply (Lp.memLp h).mono
    · exact (Complex.continuous_re.measurable.comp
        (Lp.stronglyMeasurable h).measurable).aestronglyMeasurable
    exact Eventually.of_forall (fun x => Complex.abs_re_le_norm _)
  let R := fun f : ℝ → ℝ => (∫ x, f x ∂μ) - ∫ x, f x * r x ∂unitMeasure
  have hb (f : ℝ → ℝ) (_ : Measurable f) (C : ℝ) (hc : ∀ x, |f x| ≤ C) :
      |R f| ≤ (1 + ∫ x, |r x| ∂unitMeasure) * C := by
    rw [add_mul,one_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
        (Eventually.of_forall hc)
    · rw [← Real.norm_eq_abs, ← integral_mul_const]
      apply norm_integral_le_of_norm_le ((hi.integrable one_le_two).abs.mul_const C)
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)
  have hz (f : ℝ → ℝ) (hf : Measurable f) (hc : ∃ C, ∀ x, |f x| ≤ C) :
      growthFactor ν * R f = R (pullTest m f) := by
    obtain ⟨C,hc⟩ := hc
    have h₁ := stationary_test hν hμ hf hc
    have hp : pullTest ν f = pullTest m f + pullTest g f :=
      (congrArg (fun v => pullTest v f) hmg).trans (pullTest_add hm hg₀ hf hc)
    rw [hp,integral_add' (integrable_pullTest hm hf hc) (integrable_pullTest hg₀ hf hc),
      hw f hf ⟨C,hc⟩] at h₁
    unfold R r
    rw [mul_sub,h₁,solution_test hm he hf hc]
    ring
  exact ⟨r,hi,fun f hf hc => sub_eq_zero.mp (residual_zero hm _ (zero_lt_one.trans
    (one_lt_growthFactor hν)) hr R _ hb hz f hf hc)⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
