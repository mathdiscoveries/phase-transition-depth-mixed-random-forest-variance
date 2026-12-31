/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ConstrainedLimit
public import SpectralPhaseTransitionGeneralizedHermiteLaw.HermiteGram
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapNormal
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapRatios

/-!
# Optimizing a convergent sequence of rescaled depth Gram matrices
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {k m : ℕ} {H : ℝ[X]}

/-- The scaled minimizer and the normalized minimum from the same Gram limit. -/
theorem scaled_of_gram (hν : ν (Set.Ioo 0 1) = 1) (hA : 1 < growthFactor ν)
    (hc : 0 < gapConst ν) (hH : H.eval 1 = 1)
    (hG : Tendsto (depthGram d ν k m H) atTop (𝓝 (hermiteGram ν k m)))
    (q : ℕ → ℝ[X]) (hq : ∀ D, IsMixMinimizer (forestVar d ν D) H k (q D))
    (a : ℕ → Fin (k+1) → ℝ)
    (he : ∀ D : ℕ, 1 ≤ D → q D = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a D j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ)) :
    Tendsto (fun D => depthVar d ν D k H / gapDenom d ν k m H D) atTop
        (𝓝 (hermiteConst k m * gapConst ν ^ (k+m))) ∧
    ∀ j : Fin (k + 1), Tendsto (fun D => a D j) atTop (𝓝 (limitCoeff ν k m j)) := by
  let v := fun i : Fin (k+1) => if i = Fin.last k then (1 : ℝ) else 0
  have hw : Tendsto (rootConstraint k) atTop (𝓝 v) := tendsto_pi_nhds.mpr (scale_limit k)
  refine constrained_limit (a := fun j : Fin (k+1) => limitCoeff ν k m j)
    hG hw (hermiteGram_det hc k m) ?_ ?_ ?_
  · funext i
    by_cases hi : i = Fin.last k
    · subst i
      simpa [v] using hermite_column_diag hc k m (Fin.last k)
    · have hl : i < Fin.last k := lt_of_le_of_ne (Fin.le_last i) hi
      simpa [v, hi] using hermite_column_lt hc k m i (Fin.last k) hl
  · simp [dotProduct, v, leading_limit]
  · filter_upwards [eventually_ge_atTop 1] with D hD
    exact depth_normal hν hA k m D H hH _ (hq D) (a D) (he D hD)

theorem choose_expansion (hA : 1 < growthFactor ν)
    (q : ℕ → ℝ[X]) (hq : ∀ D, IsMixMinimizer (forestVar d ν D) H k (q D)) :
    ∃ a : ℕ → Fin (k+1) → ℝ, ∀ D : ℕ, 1 ≤ D →
      q D = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a D j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ) := by
  have h (D : ℕ) : ∃ a : Fin (k+1) → ℝ, 1 ≤ D →
      q D = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ) := by
    by_cases hD : 1 ≤ D
    · obtain ⟨a,ha,_⟩ := root_expansion hA hD (hq D).1.1
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h => (hD h).elim⟩
  exact Classical.axiomOfChoice h

theorem equivalent_of_gram (hν : ν (Set.Ioo 0 1) = 1) (hA : 1 < growthFactor ν)
    (hc : 0 < gapConst ν) (hH : H.eval 1 = 1)
    (hG : Tendsto (depthGram d ν k m H) atTop (𝓝 (hermiteGram ν k m))) :
    (fun D => depthVar d ν D k H) ~[atTop] fun D =>
      gapAmplitude d ν k m H * gapScale d ν (k + m) D := by
  choose q hq _ _ using fun D => (optimal_mixture_unique d ν hν D k H hH).2
  obtain ⟨a,he⟩ := choose_expansion hA q hq
  have ht := (scaled_of_gram hν hA hc hH hG q hq a he).1
  have hn := (mul_pos (hermiteConst_pos k m) (pow_pos hc (k+m))).ne'
  apply isEquivalent_of_tendsto_one
  have hu := ht.div_const (hermiteConst k m * gapConst ν ^ (k+m))
  rw [div_self hn] at hu
  refine hu.congr' (Eventually.of_forall fun D => ?_)
  rw [Pi.div_apply, gapDenom, gapAmplitude]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
