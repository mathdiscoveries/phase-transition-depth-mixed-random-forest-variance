/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Moments

/-!
# Affine pullback on bounded real tests
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- The two forward affine maps tested at an input point, with unnormalized tilt weights. -/
noncomputable def cutTest (f : ℝ → ℝ) (x v : ℝ) :=
  √v * f (v*x) + √(1-v) * f (v+(1-v)*x)

/-- The dual action of the zero-frequency transfer operator on bounded measurable tests. -/
noncomputable def pullTest (m : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ v, cutTest f x v ∂m

theorem measurable_cutTest {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (cutTest f)) := by
  unfold Function.uncurry cutTest
  fun_prop

theorem measurable_pullTest {m : Measure ℝ} [IsFiniteMeasure m] {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (pullTest m f) :=
  (measurable_cutTest hf).stronglyMeasurable.integral_prod_right.measurable

theorem cutTest_bound {f : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x v : ℝ) :
    |cutTest f x v| ≤ (√v + √(1-v))*C := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), add_mul]
  gcongr <;> apply hb

variable {m ν μ : Measure ℝ}

theorem integrable_cutTest [IsFiniteMeasure m] (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : ℝ) :
    Integrable (cutTest f x) m :=
  (((integrable_sqrt_left hm).add (integrable_sqrt_right hm)).mul_const C).mono'
    ((measurable_cutTest hf).comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall (cutTest_bound hb x))

theorem pullTest_bound [IsFiniteMeasure m] (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : ℝ) :
    |pullTest m f x| ≤ growthFactor m * C := by
  rw [pullTest, ← Real.norm_eq_abs, growthFactor, ← integral_mul_const]
  exact norm_integral_le_of_norm_le
    (((integrable_sqrt_left hm).add (integrable_sqrt_right hm)).mul_const C)
    (Eventually.of_forall (cutTest_bound hb x))

theorem pullTest_add [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1) (hμ : ∀ᵐ v ∂μ, v ∈ Set.Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    pullTest (m+μ) f = pullTest m f + pullTest μ f :=
  funext fun x => integral_add_measure (integrable_cutTest hm hf hb x) (integrable_cutTest hμ hf hb x)

theorem stationary_test [IsProbabilityMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hμ : IsStationary ν μ) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    growthFactor ν * (∫ x, f x ∂μ) = ∫ x, pullTest ν f x ∂μ := by
  have := hμ.1
  have := isProbabilityMeasure_tiltedLaw hν
  have hA := zero_lt_one.trans (one_lt_growthFactor hν)
  conv_lhs => rw [← hμ.2.2]
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod_symm, ← integral_const_mul]
  · apply integral_congr_ae
    filter_upwards with x
    rw [tilted_expectation hν (fun p => f (p.1+p.2*x)) (by fun_prop) ⟨C,fun _ => hb _⟩,
      mul_inv_cancel_left₀ hA.ne']
    simp [pullTest,cutTest]
  · exact Integrable.of_bound (C := C) (by apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall fun _ => hb _)

theorem integrable_pullTest [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (pullTest m f) μ :=
  Integrable.of_bound (C := growthFactor m * C) (measurable_pullTest hf).aestronglyMeasurable
    (Eventually.of_forall (pullTest_bound hm hb))

end SpectralPhaseTransitionGeneralizedHermiteLaw
