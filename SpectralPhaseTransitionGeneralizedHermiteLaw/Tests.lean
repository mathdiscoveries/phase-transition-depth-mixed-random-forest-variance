/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Smoothing
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Basic

/-!
# Representation of bounded functionals on measurable tests
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- The testing space before passing to equivalence classes. -/
def testSpace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C}
  zero_mem' := ⟨measurable_const,0,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,C,hc⟩ ⟨hg,D,hd⟩
    exact ⟨hf.add hg,C+D,fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩
  smul_mem' := by
    rintro r f ⟨hf,C,hc⟩
    exact ⟨measurable_const.mul hf, |r| *C, fun x => (abs_mul r (f x)).le.trans
      (mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _))⟩

theorem testSpace_mem (f : testSpace) : Measurable (f : ℝ → ℝ) ∧
    ∃ C, ∀ x, |(f : ℝ → ℝ) x| ≤ C := f.property

theorem testSpace_memLp (f : testSpace) : MemLp (f : ℝ → ℝ) 2 unitMeasure := by
  obtain ⟨hf,C,hc⟩ := testSpace_mem f
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hc)

/-- Canonical map of the tests to the real Hilbert space. -/
noncomputable def testClass : testSpace →ₗ[ℝ] Lp ℝ 2 unitMeasure where
  toFun f := (testSpace_memLp f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (testSpace_memLp (f+g)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact (testSpace_memLp f).coeFn_toLp.symm.add (testSpace_memLp g).coeFn_toLp.symm
  map_smul' r f := by
    apply Lp.ext
    refine (testSpace_memLp (r • f)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul r _).symm
    exact (testSpace_memLp f).coeFn_toLp.symm.const_smul r

theorem testClass_rep (f : testSpace) : testClass f =ᵐ[unitMeasure] (f : ℝ → ℝ) :=
  (testSpace_memLp f).coeFn_toLp

theorem testClass_norm (f : testSpace) :
    √(∫ y, (f : ℝ → ℝ) y ^ 2 ∂unitMeasure) = ‖testClass f‖ := by
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [testClass_rep f] with x hx
  simp [hx,sq]

/-- Descend along the map to equivalence classes, then extend and apply Riesz representation. -/
theorem represent_tests (F : testSpace →ₗ[ℝ] ℝ) (B : ℝ)
    (hF : ∀ f, |F f| ≤ B * ‖testClass f‖) :
    ∃ h : Lp ℝ 2 unitMeasure, ∀ f : testSpace,
      F f = ∫ x, (f : ℝ → ℝ) x * h x ∂unitMeasure := by
  obtain ⟨g,hg⟩ := testClass.rangeRestrict.exists_rightInverse_of_surjective
    testClass.range_rangeRestrict
  have hr (x : LinearMap.range testClass) : testClass (g x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hg x)
  let G := (F.comp g).mkContinuous B (fun x => by
    change |F (g x)| ≤ B * ‖x.val‖
    simpa only [hr] using hF (g x))
  obtain ⟨u,hu,_⟩ := exists_extension_norm_eq _ G
  obtain ⟨h,rfl⟩ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 unitMeasure)).surjective u
  refine ⟨h,fun f => ?_⟩
  let y := testClass.rangeRestrict f
  have hfg := hF (f - g y)
  rw [map_sub, map_sub,hr,show y.val = testClass f from rfl,sub_self,norm_zero,mul_zero] at hfg
  have he : F f = F (g y) := sub_eq_zero.mp (abs_nonpos_iff.mp hfg)
  rw [he,show F (g y) = inner ℝ h (testClass f) from (hu y).symm,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testClass_rep f] with x hx
  simp [hx]

/-- The unnormalized contribution from a submeasure of the cut law. -/
noncomputable def pullFunctional {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    testSpace →ₗ[ℝ] ℝ where
  toFun f := ∫ x, pullTest m f x ∂μ
  map_add' f g := by
    obtain ⟨hf,C,hc⟩ := testSpace_mem f
    obtain ⟨hg,D,hd⟩ := testSpace_mem g
    rw [← integral_add (integrable_pullTest hm hf hc) (integrable_pullTest hm hg hd)]
    apply integral_congr_ae
    filter_upwards with x
    rw [pullTest, pullTest,pullTest,← integral_add (integrable_cutTest hm hf hc x)
      (integrable_cutTest hm hg hd x)]
    apply integral_congr_ae
    filter_upwards with v
    simp only [cutTest,Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' r f := by
    change _ = r * _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [pullTest,pullTest,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    simp only [cutTest,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
    ring

theorem represent_smooth {ν μ m : Measure ℝ} [IsProbabilityMeasure ν] [IsFiniteMeasure m]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hμ : IsStationary ν μ) {M : ℝ} (hM : 0 ≤ M)
    (hm : m ≤ ENNReal.ofReal M • unitMeasure) (hs : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1) :
    ∃ h : Lp ℝ 2 unitMeasure, ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, pullTest m f x ∂μ = ∫ x, f x * h x ∂unitMeasure := by
  have := hμ.1
  obtain ⟨B,_,hb⟩ := stationary_smoothing hν hμ hM hm
  have hh (f : testSpace) : |pullFunctional hs μ f| ≤ B * ‖testClass f‖ := by
    rw [← testClass_norm]
    exact hb f (testSpace_mem f).1 (testSpace_mem f).2
  obtain ⟨h,h'⟩ := represent_tests _ B hh
  exact ⟨h,fun f hf hc => h' ⟨f,hf,hc⟩⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
