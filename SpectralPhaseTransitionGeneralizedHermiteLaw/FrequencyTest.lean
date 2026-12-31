/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Duality

/-!
# Complex transfer tested against bounded functions at every frequency
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


/-- Fourier weight of a child after integration in the spatial coordinate. -/
noncomputable def childPhase (t v : ℝ) : ℂ :=
  (v:ℂ) * (v:ℂ) ^ (-(1/2) + Complex.I * t : ℂ)

/-- The scalar by which the transfer acts on the integral functional. -/
noncomputable def massFactor (ν : Measure ℝ) (t : ℝ) : ℂ :=
  ∫ v, childPhase t v + childPhase t (1-v) ∂ν

theorem childPhase_norm (t : ℝ) {v : ℝ} (hv : 0 < v) : ‖childPhase t v‖ = √v := by
  unfold childPhase
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hv]
  have he : (-(1/2) + Complex.I * t : ℂ).re = -(1/2) := by simp
  rw [he,Real.rpow_neg hv.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,
    div_eq_iff (Real.sqrt_pos.mpr hv).ne',Real.mul_self_sqrt hv.le]



theorem phase_test_branch (t : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 unitMeasure)
    {ψ : ℝ → ℂ} (hψ : Measurable ψ) {C : ℝ} (hb : ∀ x, ‖ψ x‖ ≤ C) :
    ∫ x, ψ x * branchValue t h x a ∂unitMeasure =
      childPhase t a * (∫ x, ψ (a*x) * h x ∂unitMeasure) +
      childPhase t (1-a) * (∫ x, ψ (a+(1-a)*x) * h x ∂unitMeasure) := by
  let f := fun x => ψ x * branchValue t h x a
  have hb' (x) : ‖(ψ x:ℂ)‖ ≤ C := by simpa using hb x
  have hi : Integrable f unitMeasure := by
    have hd : Measure.dirac a (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
    have hu : Integrable (fun x => branchValue t h x a) unitMeasure := by
      apply ((Lp.memLp (transferOp t (Measure.dirac a) h)).integrable one_le_two).congr
      simpa only [integral_dirac] using (transferOp_spec hd t h).2
    exact hu.bdd_mul (by fun_prop) (Eventually.of_forall hb')
  let c := fun u : ℝ => (u:ℂ) ^ (-(1/2) + Complex.I * (t:ℝ) : ℂ)
  have hl : (Set.Iio a).indicator f =ᵐ[unitMeasure]
      (Set.Ioo 0 (0+a)).indicator (fun x => c a * (ψ x * h ((x-0)/a))) := by
    filter_upwards [ae_unit_mem] with x hx
    by_cases e : x < a <;>
      simp [f, branchValue, hx.1, e, c, mul_left_comm, show x < a → ¬a < x from fun i => i.not_gt]
  have hr : (Set.Ioi a).indicator f =ᵐ[unitMeasure]
      (Set.Ioo a (a+(1-a))).indicator (fun x => c (1-a) * (ψ x * h ((x-a)/(1-a)))) := by
    filter_upwards [ae_unit_mem] with x hx
    by_cases e : a < x <;>
      simp [f, branchValue, hx.2, e, c, mul_left_comm, show a < x → ¬x < a from fun i => i.not_gt]
  have he (x : ℝ) : ψ x * branchValue t h x a =
      (Set.Iio a).indicator f x + (Set.Ioi a).indicator f x := by
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [hx, hx.not_gt, f]
    · simp [branchValue]
    · simp [hx, hx.not_gt, f]
  simp_rw [he]
  rw [integral_add (hi.indicator measurableSet_Iio) (hi.indicator measurableSet_Ioi),
    integral_congr_ae hl, integral_congr_ae hr,
    integral_affine_test le_rfl ha.1 (by linarith [ha.2]) h _ (fun x => ψ x),
    integral_affine_test ha.1.le (sub_pos.mpr ha.2) (by linarith) h _ (fun x => ψ x)]
  unfold c
  simp only [zero_add, childPhase]


theorem phase_test {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) (h : Lp ℂ 2 unitMeasure)
    {ψ : ℝ → ℂ} (hψ : Measurable ψ) {C : ℝ} (hb : ∀ x, ‖ψ x‖ ≤ C) :
    ∫ x, ψ x * transferOp t ν h x ∂unitMeasure =
      ∫ a, (childPhase t a * (∫ x, ψ (a*x) * h x ∂unitMeasure) +
        childPhase t (1-a) * (∫ x, ψ (a+(1-a)*x) * h x ∂unitMeasure)) ∂ν := by
  have hm := ae_iff.mp hν
  let F := fun x v => ψ x * branchValue t h x v
  have hi : Integrable (Function.uncurry F) (unitMeasure.prod ν) :=
    (integrable_branchValue hm t h).bdd_mul
      (hψ.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun _ => hb _)
  refine Eq.trans (b := ∫ x, ∫ v, F x v ∂ν ∂unitMeasure) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [(transferOp_spec hm t h).2] with x hx
    rw [hx,← integral_const_mul]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (hν.mono fun a ha => phase_test_branch t ha h hψ hb)

theorem frequency_mass {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) (h : Lp ℂ 2 unitMeasure) :
    ∫ x, transferOp t ν h x ∂unitMeasure = massFactor ν t * ∫ x, h x ∂unitMeasure := by
  simpa only [massFactor, one_mul, ← add_mul, integral_mul_const] using
    phase_test hν t h (ψ := fun _ => 1) measurable_const (fun _ => le_rfl)

theorem massFactor_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) : massFactor ν 0 = growthFactor ν := by
  rw [massFactor,growthFactor,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hν] with v hv
  rw [Complex.ofReal_add, childPhase, childPhase, half_power hv.1,half_power (sub_pos.mpr hv.2)]


end SpectralPhaseTransitionGeneralizedHermiteLaw
