/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Resolvent
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Duality

/-!
# Uniqueness of the solution on bounded tests
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {m g ν : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure g] [IsProbabilityMeasure ν]

theorem growth_remainder (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (h : ν = m+g) (hu : IsUnit (shiftedTransfer (growthFactor ν) m)) :
    growthFactor m < growthFactor ν := by
  have hn : g ≠ 0 := by
    intro hg
    have he : ν = m := by simpa [hg] using h
    rw [← he] at hu
    exact (spectrum.mem_iff.mp (growth_mem_spectrum hν)) hu
  rw [h, ae_add_measure_iff] at hν
  have hi := (integrable_sqrt_left hν.2).add (integrable_sqrt_right hν.2)
  have hp : 0 < growthFactor g := by
    have hh := integral_mono_ae (integrable_const 1) hi (hν.2.mono fun v hv => one_le_sqrt_add hv)
    refine lt_of_lt_of_le ?_ hh
    rw [integral_const,smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hn) (measure_ne_top _ _)
  rw [h,growthFactor,growthFactor,integral_add_measure (f := fun v => √v + √(1-v))
    ((integrable_sqrt_left hν.1).add (integrable_sqrt_right hν.1)) hi]
  exact lt_add_of_pos_right _ hp

omit [IsProbabilityMeasure ν] in
theorem residual_zero (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    (A : ℝ) (ha : 0 < A) (hr : growthFactor m < A) (R : (ℝ → ℝ) → ℝ) (K : ℝ)
    (hb : ∀ f : ℝ → ℝ, Measurable f → ∀ C, (∀ x, |f x| ≤ C) → |R f| ≤ K*C)
    (he : ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      A * R f = R (pullTest m f)) :
    ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → R f = 0 := by
  have hp : 0 ≤ growthFactor m := integral_nonneg fun v => by positivity
  have h (n : ℕ) : ∀ f : ℝ → ℝ, Measurable f → ∀ C, (∀ x, |f x| ≤ C) →
      |R f| ≤ (growthFactor m / A) ^ n * (K*C) := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      intro f hf C hc
      have hx := ih (pullTest m f) (measurable_pullTest hf) _ (pullTest_bound hm hc)
      rw [← he f hf ⟨C,hc⟩, abs_mul, abs_of_pos ha] at hx
      apply le_of_mul_le_mul_left _ ha
      refine hx.trans_eq ?_
      rw [pow_succ]
      field_simp
  rintro f hf ⟨C,hc⟩
  apply abs_nonpos_iff.mp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp ha.le)
    ((div_lt_one ha).mpr hr)).mul_const (K*C)
  rw [zero_mul] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun n => h n f hf C hc)

omit [IsFiniteMeasure m] in
theorem solve_shift {A : ℝ} (hu : IsUnit (shiftedTransfer A m)) (f : Lp ℝ 2 unitMeasure) :
    ∃ h : Lp ℂ 2 unitMeasure, ∀ᵐ x ∂unitMeasure,
      A * (h x).re - (transferOp 0 m h x).re = f x := by
  let F := fun x => (f x : ℂ)
  have hf : MemLp F 2 unitMeasure := by
    apply (Lp.memLp f).mono
    · exact (Complex.continuous_ofReal.measurable.comp
        (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
    exact Eventually.of_forall fun _ => by simp [F]
  obtain ⟨u,hue⟩ := hu
  let h := (↑(u⁻¹) : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure) (hf.toLp F)
  have he : (A:ℂ) • h - transferOp 0 m h = hf.toLp F := by
    change shiftedTransfer A m h = _
    rw [← hue]
    exact DFunLike.congr_fun u.mul_inv (hf.toLp F)
  refine ⟨h,?_⟩
  have hr := hf.coeFn_toLp
  rw [← he] at hr
  filter_upwards [hr,Lp.coeFn_sub ((A:ℂ) • h) (transferOp 0 m h),Lp.coeFn_smul (A:ℂ) h]
    with x hx hy hz
  rw [hy,Pi.sub_apply,hz,Pi.smul_apply,smul_eq_mul] at hx
  simpa [F,Complex.re_ofReal_mul] using congrArg Complex.re hx

end SpectralPhaseTransitionGeneralizedHermiteLaw
