/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProjectionWeight
public import SpectralPhaseTransitionGeneralizedHermiteLaw.DominantGram
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapScale

/-!
# Exact normalization of the principal part of the local Gram integral
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "π" => Real.pi
local notation "E" => Lp ℂ 2 unitMeasure

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

theorem gaussian_volume_factor (d : ℕ) :
    √π ^ d / (2 * π)^d = 1 / (4 * π)^((d:ℝ)/2) := by
  rw [show (d:ℝ)/2 = 1/2 * (d:ℝ) by ring,Real.rpow_mul (by positivity),
    ← Real.sqrt_eq_rpow,Real.rpow_natCast, Real.sqrt_mul (by norm_num),
    show √(4:ℝ) = 2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
    ← div_pow,← (one_pow d : (1:ℝ)^d = 1),← div_pow]
  congr 1
  have hp := Real.pi_pos
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- The volume and seed factors are extracted before passing to the normal equations.
The amplitude uses the residual polynomial after the fixed root is removed. -/
theorem local_projection_limit (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {v : ℝ → E} (hv : Continuous v) (he : v =ᶠ[𝓝 0] localVector ν)
    (P : ℝ[X]) (d : ℕ) [NeZero d] :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (k m : ℕ) (i j : Fin (k+1)),
      Tendsto (fun D : ℕ => (√D)^d * (∫ y in Metric.closedBall (0 : Fin d → ℝ) δ,
        projectionWeight ν v P y * phaseProduct m i j (symbolRoot ν D y) *
          (‖logSymbol ν y‖ ^ 2)^D) / (2*π)^d) atTop
        (𝓝 (gapBase d ν * P.eval (growthFactor ν)^2 * hermiteGram ν k m i j)) := by
  have ha := ae_unit_of_prob hν
  obtain ⟨hn,_,_,_⟩ := gap_stationary_density ν hν hf hs
  obtain ⟨hA,hc,_⟩ := gap_constants d hν hf hs
  obtain ⟨L,hL,ht⟩ := symbol_linear ha d
  have hw := projectionWeight_continuous ha hv P d
  let B := ‖projectionWeight ν v P (0 : Fin d → ℝ)‖ + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hb := (hw.norm.tendsto 0).eventually
    (gt_mem_nhds (show ‖projectionWeight ν v P (0 : Fin d → ℝ)‖ < B by unfold B; linarith))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ((symbol_bound ha hn d).and (ht.and hb))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with δ hδ hδ'
  intro k m i j
  have hsub := (Metric.closedBall_subset_ball (x:=(0 : Fin d → ℝ)) (show δ < r from hδ')).trans hu
  have hl := (dominant_gram ha hn hA hc measurableSet_closedBall
    (Metric.closedBall_mem_nhds (0 : Fin d → ℝ) (show 0 < δ from hδ))
    (fun _ h => (hsub h).1) hL (fun _ h => (hsub h).2.1) _ hw.measurable hw.continuousAt
    hB (fun _ h => le_of_lt (hsub h).2.2) k m i j).div_const ((2 * π)^d)
  rw [projectionWeight_zero hν hs he] at hl
  convert hl using 2
  unfold gapBase
  rw [show ∀ b c e f : ℝ, b * (c / e) * f / (2 * π)^d =
      b * ((c / (2 * π)^d) / e) * f from fun b c e f => by ring,gaussian_volume_factor]
  ring


end SpectralPhaseTransitionGeneralizedHermiteLaw
