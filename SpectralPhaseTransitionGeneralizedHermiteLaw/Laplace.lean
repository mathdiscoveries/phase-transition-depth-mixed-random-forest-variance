/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PhaseLimit

/-!
# Dominated convergence on the expanding transverse box
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal

variable {r : ℕ}
open Real (exp)

theorem measurable_phaseBox (r : ℕ) : MeasurableSet (phaseBox r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem scaled_in_box (x : Fin r → ℝ) : ∀ᶠ D : ℕ in atTop, (√D)⁻¹ • x ∈ phaseBox r := by
  have h (i : Fin r) : ∀ᶠ D : ℕ in atTop, ((√D)⁻¹ • x) i ∈ Set.Ioo (-Real.pi) Real.pi :=
    ((tendsto_pi_nhds.mp (scale_vector_limit x)) i).eventually
      (Ioo_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))
  exact (eventually_all.mpr h).mono fun _ hx i _ => Set.Ioo_subset_Ioc_self (hx i)

theorem scaled_bound (x : Fin r → ℝ) {D : ℕ} (hD : 0 < D)
    (h : (√D)⁻¹ • x ∈ phaseBox r) :
    (‖transverse ((√D)⁻¹ • x)‖ ^ 2) ^ D ≤
      ∏ i, exp (-(4 / Real.pi^2 / ((r:ℝ)+1)^2) * (x i)^2) := by
  refine (pow_le_pow_left₀ (sq_nonneg _) (transverse_bound h) D).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_sum]
  congr 1
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem laplace_box (g : (Fin r → ℝ) → ℝ) (hg : Continuous g) :
    Tendsto (fun D : ℕ => (√D)^r * ∫ y in phaseBox r, g y * (‖transverse y‖ ^ 2)^D)
      atTop (𝓝 (g 0 * (√(Real.pi * ((r:ℝ)+1)) ^ (r+1) / √Real.pi))) := by
  let F := fun (D : ℕ) => (phaseBox r).indicator fun y => g y * (‖transverse y‖ ^ 2)^D
  have hc : IsCompact (Set.univ.pi fun _ : Fin r => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (fun _ _ =>
    ⟨(neg_nonpos.mpr Real.pi_pos.le),Real.pi_pos.le⟩))
  let b := 4 / Real.pi^2 / ((r:ℝ)+1)^2
  have hb : 0 < b := by unfold b; positivity
  let B := fun x : Fin r → ℝ => M * ∏ i, exp (-b * (x i)^2)
  have hB : Integrable B := by
    simpa only [B,add_zero] using ((gaussian_vector (r:=r) hb 0).1.const_mul M)
  have hmeas (D : ℕ) : Measurable (F D) :=
    (hg.measurable.mul ((transverse_continuous.norm.measurable.pow_const 2).pow_const D)).indicator
      (measurable_phaseBox _)
  have ht : Tendsto (fun D : ℕ => ∫ x, F D ((√D)⁻¹ • x)) atTop
      (𝓝 (∫ x : Fin r → ℝ, g 0 * exp (transverseExponent x))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun D =>
        ((hmeas D).comp ((measurable_const (a:=(√D)⁻¹)).smul measurable_id)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with D hD
      filter_upwards with x
      by_cases h : (√D)⁻¹ • x ∈ phaseBox r
      · have hh := hM ((√D)⁻¹ • x) (fun i hi => Set.Ioc_subset_Icc_self (h i hi))
        rw [show F D _ = _ from Set.indicator_of_mem h _,norm_mul,
          Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) D)]
        exact mul_le_mul hh (scaled_bound x hD h) (by positivity) hM0
      · rw [show F D _ = _ from Set.indicator_of_notMem h _,norm_zero]
        exact mul_nonneg hM0 (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    · exact hB
    · filter_upwards with x
      refine (((hg.tendsto _).comp (scale_vector_limit x)).mul (transverse_limit x)).congr' ?_
      filter_upwards [scaled_in_box x] with D hD
      exact (Set.indicator_of_mem hD (fun y => g y * (‖transverse y‖ ^ 2)^D)).symm
  rw [integral_const_mul,transverse_integral] at ht
  refine ht.congr' (Eventually.of_forall fun D => ?_)
  dsimp only
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (F D) (Real.sqrt_nonneg _),
    Module.finrank_pi,Fintype.card_fin,smul_eq_mul]
  unfold F
  rw [integral_indicator (measurable_phaseBox _)]

end SpectralPhaseTransitionGeneralizedHermiteLaw
