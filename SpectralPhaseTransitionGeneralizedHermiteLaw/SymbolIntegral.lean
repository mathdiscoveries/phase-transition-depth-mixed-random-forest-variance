/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.GaussianWeight
public import SpectralPhaseTransitionGeneralizedHermiteLaw.SymbolBound
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local Laplace limit for multipliers with polynomial growth after scaling
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open Real (exp)
open Matrix

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

theorem logSymbol_continuous (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (d : ℕ) [NeZero d] :
    Continuous (logSymbol ν (d:=d)) := by
  unfold logSymbol
  exact (continuous_const (y:=((d:ℝ)⁻¹:ℝ))).smul (continuous_finsetSum _ fun i _ =>
    (smooth_logLength hν d).1.continuous.comp (continuous_apply i))

/-- This is the local part of the rescaled Gram integral. The region is any measurable
neighborhood on which the quadratic bound holds. -/
theorem symbol_integral (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) {U : Set (Fin d → ℝ)} (hm : MeasurableSet U)
    (hu : U ∈ 𝓝 0) (hl : ∀ y ∈ U, ‖logSymbol ν y‖ ^ 2 ≤
      Real.exp (-(varLog ν / 2 / d) * ∑ i, y i ^ 2))
    (g : ℕ → (Fin d → ℝ) → ℝ) (hg : ∀ D, Measurable (g D))
    {M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (hb : ∀ D : ℕ, 0 < D → ∀ x : Fin d → ℝ, (√D)⁻¹ • x ∈ U →
      ‖g D ((√D)⁻¹ • x)‖ ≤ M * ‖x‖ ^ n)
    (w : (Fin d → ℝ) → ℝ)
    (hw : ∀ x, Tendsto (fun D : ℕ => g D ((√D)⁻¹ • x)) atTop (𝓝 (w x))) :
    Tendsto (fun D : ℕ => (√D)^d * ∫ y in U, g D y * (‖logSymbol ν y‖ ^ 2)^D)
      atTop (𝓝 (∫ x : Fin d → ℝ, w x * exp (-(x ⬝ᵥ (covMatrix d ν *ᵥ x))))) := by
  let F := fun (D : ℕ) => U.indicator fun y => g D y * (‖logSymbol ν y‖ ^ 2)^D
  let b := varLog ν / 2 / d
  have hpos := varLog_pos hν hne
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hb' : 0 < b := by unfold b; positivity
  let B := fun x : Fin d → ℝ => M * (‖x‖ ^ n * ∏ i, exp (-b * (x i)^2))
  have hB : Integrable B := (gaussian_weight hb' n).const_mul M
  have hmeas (D : ℕ) : Measurable (F D) :=
    ((hg D).mul (((logSymbol_continuous hν d).norm.measurable.pow_const 2).pow_const D)).indicator hm
  have ht : Tendsto (fun D : ℕ => ∫ x, F D ((√D)⁻¹ • x)) atTop
      (𝓝 (∫ x : Fin d → ℝ, w x * exp (-(x ⬝ᵥ (covMatrix d ν *ᵥ x))))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun D =>
        ((hmeas D).comp ((measurable_const (a:=(√D)⁻¹)).smul measurable_id)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with D hD
      filter_upwards with x
      by_cases h : (√D)⁻¹ • x ∈ U
      · rw [show F D _ = _ from Set.indicator_of_mem h _,norm_mul,
          Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) D)]
        unfold B
        rw [← mul_assoc]
        exact mul_le_mul (hb D hD x h) (symbol_scaled_bound x hD (hl _ h)) (by positivity) (by positivity)
      · rw [show F D _ = _ from Set.indicator_of_notMem h _,norm_zero]
        exact mul_nonneg hM (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    · exact hB
    · filter_upwards with x
      refine ((hw x).mul (symbol_limit hν x)).congr' ?_
      filter_upwards [(scale_vector_limit x).eventually hu] with D hD
      exact (Set.indicator_of_mem hD (fun y => g D y * (‖logSymbol ν y‖ ^ 2)^D)).symm
  refine ht.congr' (Eventually.of_forall fun D => ?_)
  dsimp only
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (F D) (Real.sqrt_nonneg _),
    Module.finrank_pi,Fintype.card_fin,smul_eq_mul]
  unfold F
  rw [integral_indicator hm]


end SpectralPhaseTransitionGeneralizedHermiteLaw
