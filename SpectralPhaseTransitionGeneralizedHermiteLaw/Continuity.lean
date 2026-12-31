/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Frequency

/-!
# Operator norm continuity in the frequency variable
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Pair with the average itself and apply Cauchy–Schwarz before integrating over cuts. -/
theorem average_norm_lintegral {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {F : X → ℝ → ℂ}
    (hm : Measurable (Function.uncurry F)) {g : Lp ℂ 2 μ}
    (hg : g =ᵐ[μ] fun x => ∫ a, F x a ∂ν) {w : ℝ → ℝ≥0∞}
    (he : ∀ᵐ a ∂ν, ∫⁻ x, ‖F x a‖ₑ ^ 2 ∂μ ≤ w a ^ 2) :
    ‖g‖ₑ ≤ ∫⁻ a, w a ∂ν := by
  by_cases hn : ‖g‖ₑ = 0
  · exact hn.le.trans bot_le
  apply (ENNReal.mul_le_mul_iff_right hn enorm_ne_top).mp
  have hgm := (Lp.stronglyMeasurable g).measurable.enorm
  rw [← sq, ← lintegral_norm_sq, ← lintegral_const_mul' _ _ enorm_ne_top]
  calc
    _ ≤ ∫⁻ x, ∫⁻ a, ‖g x‖ₑ * ‖F x a‖ₑ ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hg] with x hx
      rw [sq, lintegral_const_mul' _ _ enorm_ne_top]
      exact mul_le_mul_right (by rw [hx]; exact enorm_integral_le_lintegral_enorm _) _
    _ ≤ _ := by
      rw [lintegral_lintegral_swap ((hgm.comp measurable_fst).mul hm.enorm).aemeasurable]
      apply lintegral_mono_ae
      filter_upwards [he] with a ha
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (g := fun x => ‖F x a‖ₑ) hgm.aemeasurable (hm.comp measurable_prodMk_right).enorm.aemeasurable
      simp only [Pi.mul_apply, ENNReal.rpow_two, lintegral_norm_sq] at h
      have hs : ∀ r : ℝ≥0∞, (r ^ 2) ^ (1/(2:ℝ)) = r := fun r => by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      rw [hs] at h
      exact h.trans (mul_le_mul_right ((ENNReal.rpow_le_rpow ha (by positivity : (0:ℝ) ≤ 1/2)).trans_eq
        (hs _)) _)


theorem transfer_variation {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν (Set.Ioo 0 1)ᶜ = 0)
    (t s : ℝ) :
    ‖transferOp t ν - transferOp s ν‖ ≤ ∫ v, phaseChange t s v ∂ν := by
  have hi : Integrable (phaseChange t s) ν :=
    (integrable_const (4:ℝ)).mono' (phaseChange_measurable t s).aestronglyMeasurable
      ((ae_mem_unit hν).mono fun _ hv => phaseChange_bound t s hv)
  have hp : 0 ≤ ∫ v, phaseChange t s v ∂ν := integral_nonneg (phaseChange_nonneg t s)
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro h
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp (norm_nonneg _)),
    ENNReal.ofReal_mul hp, ofReal_norm, ofReal_norm,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (phaseChange_nonneg t s)),
    ← lintegral_mul_const' _ _ enorm_ne_top]
  let F := fun x v => branchValue t h x v - branchValue s h x v
  have hm : Measurable (Function.uncurry F) := (branch_joint t h).sub (branch_joint s h)
  refine average_norm_lintegral hm ?_ ((ae_mem_unit hν).mono fun _ hv =>
    phaseChange_energy t s h hv)
  obtain ⟨ht,ht'⟩ := transferOp_spec hν t h
  obtain ⟨hs,hs'⟩ := transferOp_spec hν s h
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [ht, ht', hs, hs'] with x htx htx' hsx hsx'
  exact (congrArg₂ (· - ·) htx' hsx').trans (integral_sub htx hsx).symm

/-- Lemma 2.1(2) for a finite measure supported on the open interval. -/
theorem transfer_continuous {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν (Set.Ioo 0 1)ᶜ = 0) :
    Continuous fun t => transferOp t ν := by
  rw [continuous_iff_continuousAt]
  intro s
  have hc : Continuous fun t => ∫ v, phaseChange t s v ∂ν :=
    continuous_of_dominated (bound := fun _ => 4)
      (fun t => (phaseChange_measurable t s).aestronglyMeasurable)
      (fun t => (ae_mem_unit hν).mono fun _ hv => phaseChange_bound t s hv)
      (integrable_const _) ((ae_mem_unit hν).mono fun _ hv => phaseChange_continuous s hv)
  have hz : ∫ v, phaseChange s s v ∂ν = 0 := by simp [phaseChange]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun t => transfer_variation hν t s)
  exact hz ▸ hc.tendsto s

end SpectralPhaseTransitionGeneralizedHermiteLaw
