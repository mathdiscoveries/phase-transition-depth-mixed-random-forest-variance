/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.FiberInner
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapMean
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PairError

/-!
# From exterior power bounds to the Hermite Gram limit
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "π" => Real.pi
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : ℝ → E}

theorem axis_estimate (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hv : Continuous v) {δ q L : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (hL : 0 ≤ L)
    (he : ∀ n t, ‖normalizedFiber ν n t - leadingFiber ν v δ n t‖ ≤
        L * q^n * ‖(seed_frequency_mem t).toLp‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m n, ‖axisOverlap ν m n‖ ≤ B ∧
      ‖axisOverlap ν m n - ∫ x in Metric.closedBall (0:ℝ) δ, axisMoment ν v m n x‖ ≤ B * (q^m + q^n) := by
  let K := (1+L+L)^2
  let w := fun t => K * ‖fiberPair ν 0 0 t‖
  have hw : Integrable w := (fiberPair_integral hν 0 0).1.norm.const_mul _
  refine ⟨∫ t, w t,integral_nonneg (fun t => by unfold w K; positivity),fun m n => ?_⟩
  let F := fun t => (2*π)⁻¹ • inner ℂ (normalizedFiber ν m t) (normalizedFiber ν n t)
  let G := (Metric.closedBall (0:ℝ) δ).indicator (axisMoment ν v m n)
  have hb (t) : ‖F t‖ ≤ w t ∧ ‖F t - G t‖ ≤ w t * (q^m+q^n) := by
    have hx := inner_approx (f:=fun k => normalizedFiber ν k t)
      (g:=fun k => leadingFiber ν v δ k t) hq hL
      (a:=‖(seed_frequency_mem t).toLp‖) (by simp [normalizedFiber,fiberVector])
      (fun k => leading_bound hν v δ k t) (fun k => he k t) m n
    have ew : w t = K * (‖(2*π)⁻¹‖ * ‖(seed_frequency_mem t).toLp‖^2) := by
      simp [w,fiberPair,fiberVector,inner_self_eq_norm_sq_to_K]
    dsimp only [F,G]
    rw [ew,← leading_pair,← smul_sub,norm_smul,norm_smul]
    constructor
    · refine (mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _)).trans_eq ?_
      unfold K
      ring
    · refine (mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _)).trans_eq ?_
      unfold K
      ring
  obtain ⟨hf,ha⟩ := normalized_pair hν m n
  have hg : Integrable (fun t => F t - G t) := by
    have hm : AEStronglyMeasurable G volume := by
      have hc := (smooth_logLength hν 1).1.continuous
      have hs := seed_mass_continuous
      unfold G
      apply Measurable.aestronglyMeasurable
      apply Measurable.indicator _ measurableSet_closedBall
      apply Continuous.measurable
      unfold axisMoment
      fun_prop
    exact (hw.mul_const _).mono' (hf.1.sub hm) (Eventually.of_forall fun t => (hb t).2)
  have hi : Integrable G := by
    change Integrable F at hf
    have hu : Integrable (F - (F - G)) := hf.sub hg
    rwa [sub_sub_cancel] at hu
  rw [← ha,← integral_indicator measurableSet_closedBall,← integral_sub hf hi,
    ← integral_mul_const]
  exact ⟨norm_integral_le_of_norm_le hw (Eventually.of_forall fun t => (hb t).1),
    norm_integral_le_of_norm_le (hw.mul_const _) (Eventually.of_forall fun t => (hb t).2)⟩

/-- The remaining spectral estimate concerns only single-coordinate transfer powers
outside each fixed interval about the origin. -/
theorem gram_of_exterior (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (hout : ∀ δ : ℝ, 0 < δ → ∃ R C : ℝ, 1 < R ∧ R < growthFactor ν ∧ 1 ≤ C ∧
      ∀ t ∉ Metric.closedBall (0:ℝ) δ, ∀ n : ℕ, ‖transferOp t ν ^ n‖ ≤ C * R^n)
    (d : ℕ) [NeZero d] (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1)
    (hm : H.rootMultiplicity (growthFactor ν) = m) :
    Tendsto (depthGram d ν k m H) atTop (𝓝 (hermiteGram ν k m)) := by
  have ha := ae_unit_of_prob hν
  obtain ⟨v,hv,he⟩ := extend_vector ha hs
  refine gram_of_moments hν hf hs hv he ?_ k m H hH hm
  filter_upwards [fiber_estimate ha hs hv he hout] with δ hδ
  obtain ⟨q,L,hq,hL,he'⟩ := hδ
  obtain ⟨B,hB,h⟩ := axis_estimate ha hv hq hL he'
  exact pair_error_of_axis ha hv hq hB h d


end SpectralPhaseTransitionGeneralizedHermiteLaw
