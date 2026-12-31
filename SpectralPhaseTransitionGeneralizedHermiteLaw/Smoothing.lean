/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Endpoint

/-!
# A bounded cut density tested along an affine interval
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem real_mean_le_sqrt {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : MemLp f 2 μ) : ∫ x, |f x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) μ)
    (memLp_const (1:ℝ))
  simpa [Real.norm_eq_abs, Real.rpow_two, Real.sqrt_eq_rpow] using h

theorem integral_affine_sq {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) {a b : ℝ} (ha : 0 < a) (hb' : 0 ≤ b) (hs : b+a ≤ 1) :
    a * (∫ v, f (b+a*v) ^ 2 ∂unitMeasure) ≤ ∫ y, f y ^ 2 ∂unitMeasure := by
  let S := Set.Ioo (0:ℝ) 1
  have hi : (fun v => b+a*v) '' S ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨add_pos_of_nonneg_of_pos hb' (mul_pos ha hx.1),
      by linarith [mul_lt_mul_of_pos_left hx.2 ha]⟩
  have hu : MemLp f 2 unitMeasure :=
    MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun v => b+a*v) (f' := fun _ => a)
    (s := S) measurableSet_Ioo (fun x _ => by
      simpa using (((hasDerivAt_id x).const_mul a).const_add b).hasDerivWithinAt)
    (fun x _ y _ e => mul_left_cancel₀ ha.ne' (add_left_cancel e)) (fun y => f y ^ 2)
  simp only [abs_of_pos ha,smul_eq_mul,integral_const_mul] at h
  refine h.ge.trans ?_
  exact integral_mono_measure (Measure.restrict_mono hi le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) hu.integrable_sq

/-- Taking the cutoff below the ratio of the test norms also treats degenerate intervals. -/
theorem integral_affine_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) {a b e : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hs : b+a ≤ 1)
    (he : 0 < e) :
    ∫ v, |f (b+a*v)| ∂unitMeasure ≤ edgeWeight e a * (√(∫ y, f y ^ 2 ∂unitMeasure) + √e * C) := by
  have hc := (abs_nonneg _).trans (hb 0)
  have hF : MemLp (fun v => f (b+a*v)) 2 unitMeasure :=
    MemLp.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) C
      (Eventually.of_forall fun _ => hb _)
  have he' := Real.sqrt_pos.mpr he
  rcases le_total a e with h | h
  · rw [edgeWeight,max_eq_left h,le_inv_mul_iff₀ he']
    have hh := integral_mono (hF.integrable one_le_two |>.abs) (integrable_const C)
      (fun v => hb _)
    rw [integral_const,probReal_univ,one_smul] at hh
    exact (mul_le_mul_of_nonneg_left hh he'.le).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  · have h' := he.trans_le h
    rw [edgeWeight,max_eq_right h,le_inv_mul_iff₀ (Real.sqrt_pos.mpr h')]
    have hh := Real.sqrt_le_sqrt (integral_affine_sq hf hb h' hb' hs)
    rw [Real.sqrt_mul ha] at hh
    exact (mul_le_mul_of_nonneg_left (real_mean_le_sqrt hF) (Real.sqrt_nonneg _)).trans
      (hh.trans (le_add_of_nonneg_right (by positivity)))

theorem pullTest_smoothing {m : Measure ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : m ≤ ENNReal.ofReal M • unitMeasure)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) {e x : ℝ}
    (he : 0 < e) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |pullTest m f x| ≤ M * (endpointTest e x * (√(∫ y, f y ^ 2 ∂unitMeasure) + √e*C)) := by
  let g := fun v => |f (0+x*v)|
  let h := fun v => |f (x+(1-x)*v)|
  have hg : Integrable g unitMeasure :=
    Integrable.of_bound (C := C) (by apply Measurable.aestronglyMeasurable; unfold g; fun_prop)
      (Eventually.of_forall fun v => by simpa only [g, Real.norm_eq_abs, abs_abs] using hb (0+x*v))
  have hh : Integrable h unitMeasure :=
    Integrable.of_bound (C := C) (by apply Measurable.aestronglyMeasurable; unfold h; fun_prop)
      (Eventually.of_forall fun v => by simpa only [h, Real.norm_eq_abs, abs_abs] using hb (x+(1-x)*v))
  have hi := (hg.add hh).smul_measure (c := ENNReal.ofReal M) ENNReal.ofReal_ne_top
  have hm' : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1 :=
    ae_iff.mpr (nonpos_iff_eq_zero.mp ((hm _).trans_eq (by
      rw [Measure.smul_apply, ae_iff.mp ae_unit_mem, smul_zero])))
  rw [pullTest, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mono_measure hm) ?_).trans
    ((integral_mono_measure hm (Eventually.of_forall fun v => add_nonneg (abs_nonneg _) (abs_nonneg _))
      hi).trans ?_)
  · filter_upwards [hm'] with v hv
    rw [Real.norm_eq_abs,cutTest,Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _),
      show v+(1-v)*x = x+(1-x)*v by ring,show v*x = 0+x*v by ring]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hv.2.le))
      (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr (by linarith [hv.1])))
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hM,smul_eq_mul]
    simp only [Pi.add_apply]
    rw [integral_add hg hh,endpointTest,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (integral_affine_bound hf hb hx.1 le_rfl (by linarith [hx.2]) he)
      (integral_affine_bound hf hb (sub_nonneg.mpr hx.2) hx.1 (by linarith) he)) hM

theorem stationary_smoothing {ν μ m : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hμ : IsStationary ν μ) {M : ℝ} (hM : 0 ≤ M)
    (hm : m ≤ ENNReal.ofReal M • unitMeasure) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      |∫ x, pullTest m f x ∂μ| ≤ B * √(∫ y, f y ^ 2 ∂unitMeasure) := by
  have := hμ.1
  obtain ⟨K,hK,hk⟩ := stationary_endpoint_bound hν hμ
  refine ⟨M*K,by positivity,fun f hf ⟨C,hb⟩ => ?_⟩
  have hc := (abs_nonneg _).trans (hb 0)
  let N := √(∫ y, f y ^ 2 ∂unitMeasure)
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  have ht : Tendsto (fun e : ℝ => M*K*(N+√e*C)) (𝓝[>] 0) (𝓝 (M*K*N)) := by
    simpa using ((show Continuous (fun e : ℝ => M*K*(N+√e*C)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  have hi := Integrable.of_bound (μ := μ) (C := 2*(√e)⁻¹)
    (measurable_endpointTest e).aestronglyMeasurable (Eventually.of_forall (endpointTest_bound he))
  have hj : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1 :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hμ.2.1)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi.mul_const (N+√e*C)).const_mul M)
    (hj.mono fun x hx => pullTest_smoothing hM hm hf hb he hx)).trans ?_
  rw [integral_const_mul, integral_mul_const, mul_assoc M K]
  gcongr
  exact hk e he

end SpectralPhaseTransitionGeneralizedHermiteLaw
