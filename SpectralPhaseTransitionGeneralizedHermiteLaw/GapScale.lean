/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Density
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Moments
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Price
public import SpectralPhaseTransitionGeneralizedHermiteLaw.FixedRoots
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Separating the depth dependence of the generalized Hermite equivalent
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


/-- The part of the predicted leading constant common to all polynomial shifts. -/
noncomputable def gapBase (d : ℕ) [NeZero d] (ν : Measure ℝ) : ℝ :=
  (32 * densitySq ν / 9) ^ d / ((4 * Real.pi) ^ ((d : ℝ) / 2) * √(covMatrix d ν).det)

/-- Depth-independent factor in the predicted variance, with root order supplied separately. -/
noncomputable def gapAmplitude (d : ℕ) [NeZero d] (ν : Measure ℝ) (k m : ℕ) (H : ℝ[X]) : ℝ :=
  gapBase d ν * leadValue (growthFactor ν) H ^ 2 * hermiteConst k m * gapConst ν ^ (k + m)

/-- The depth factor with a total of `s` root cancellations. -/
noncomputable def gapScale (d : ℕ) (ν : Measure ℝ) (s D : ℕ) : ℝ :=
  growthFactor ν ^ (2 * D) * (D : ℝ) ^ (-(d : ℝ) / 2 - s)

variable {d : ℕ} [NeZero d] {ν : Measure ℝ}

theorem gap_constants [IsProbabilityMeasure ν] (d : ℕ) [NeZero d] (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) :
    1 < growthFactor ν ∧ 0 < gapConst ν ∧ 0 < gapBase d ν := by
  obtain ⟨hn, _, _, hr⟩ := gap_stationary_density ν hν hf hs
  have h := tilted_law_setup ν hν
  obtain ⟨_, hc, hd⟩ := h.2.2.2.2.2.2.2.2 hn
  have hh := (hd d).2
  have hp : 0 < densitySq ν := by linarith
  refine ⟨h.1.1, hc, ?_⟩
  unfold gapBase
  positivity

theorem gapAmplitude_pos (hA : 1 < growthFactor ν) (hc : 0 < gapConst ν) (hb : 0 < gapBase d ν)
    (k m : ℕ) {H : ℝ[X]} (hH : H.eval 1 = 1) : 0 < gapAmplitude d ν k m H := by
  obtain ⟨_, _, _, hn⟩ := leadValue_factorization hA hH rfl
  have hh := hermiteConst_pos k m
  unfold gapAmplitude
  positivity

theorem gapScale_pos (hA : 1 < growthFactor ν) (d s : ℕ) {D : ℕ} (hD : 0 < D) :
    0 < gapScale d ν s D := by
  have hp : 0 < growthFactor ν := by linarith
  unfold gapScale
  positivity

theorem gapScale_ratio (hA : 1 < growthFactor ν) (d i j : ℕ) {D : ℕ} (hD : 0 < D) :
    gapScale d ν i D / gapScale d ν j D = (D : ℝ) ^ (-((i : ℝ) - j)) := by
  have hp : 0 < growthFactor ν := by linarith
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  rw [gapScale, gapScale, mul_div_mul_left _ _ (by positivity), ← Real.rpow_sub hd]
  congr 1
  ring

theorem gapScale_strict (hA : 1 < growthFactor ν) (d : ℕ) {i j : ℕ} (hij : i < j) :
    ¬ gapScale d ν i =O[atTop] gapScale d ν j := by
  have h : gapScale d ν j =o[atTop] gapScale d ν i := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop 0] with D hD
      exact fun he => ((gapScale_pos hA d i hD).ne' he).elim
    · have hlt : (i : ℝ) < j := by exact_mod_cast hij
      refine Tendsto.congr' ?_ ((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp
        tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_gt_atTop 0] with D hD
      exact (gapScale_ratio hA d j i hD).symm
  apply h.not_isBigO
  exact ((eventually_gt_atTop 0).mono fun D hD => (gapScale_pos hA d j hD).ne').frequently

theorem gapScale_formula (k m : ℕ) (H : ℝ[X]) {D : ℕ} (hD : 0 < D) :
    gapAmplitude d ν k m H * gapScale d ν (k + m) D =
      (32 * densitySq ν / 9) ^ d * leadValue (growthFactor ν) H ^ 2 * growthFactor ν ^ (2 * D) *
        (hermiteConst k m * (gapConst ν / D) ^ (k + m)) *
        (1 / ((4 * Real.pi * D) ^ ((d : ℝ) / 2) * √(covMatrix d ν).det)) := by
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  rw [gapAmplitude, gapBase, gapScale, neg_div, Real.rpow_sub hp, Real.rpow_neg hp.le,
    Real.rpow_natCast, Real.mul_rpow (by positivity) hp.le, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
