/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestRows
public import SpectralPhaseTransitionGeneralizedHermiteLaw.RadiusBounds

/-!
# Spectral bounds and the exponential rate of the forest norm
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Absorb the dimension-dependent constant by enlarging the exponential rate. -/
theorem rate_of_bounds (f : ℕ → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ R : ℝ, r < R → ∃ C : ℝ, ∀ D : ℕ, f D ≤ ENNReal.ofReal (C * (R ^ 2) ^ D)) :
    limsup (fun D : ℕ => f D ^ (1 / (D : ℝ))) atTop ≤ ENNReal.ofReal r ^ 2 := by
  rw [← ENNReal.ofReal_pow hr]
  have ht : Tendsto (fun S : ℝ => ENNReal.ofReal (S ^ 2)) (𝓝[>] r) (𝓝 (ENNReal.ofReal (r ^ 2))) :=
    ENNReal.tendsto_ofReal (continuousWithinAt_id.pow 2)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with S (hS : r < S)
  obtain ⟨R,hR,hRS⟩ := exists_between hS
  obtain ⟨C,hC⟩ := hb R hR
  have hp := hr.trans_lt hS
  have hq : R ^ 2 / S ^ 2 < 1 := (div_lt_one (by positivity)).mpr
    (pow_lt_pow_left₀ hRS (hr.trans hR.le) two_ne_zero)
  have hc : Tendsto (fun D : ℕ => C * (R ^ 2 / S ^ 2) ^ D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul C
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 0,hc.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity)] at he
  refine (ENNReal.rpow_le_rpow ((hC n).trans (ENNReal.ofReal_le_ofReal he.le))
    (by positivity : (0:ℝ) ≤ 1/n)).trans_eq ?_
  rw [ENNReal.ofReal_pow (sq_nonneg S),← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0), ENNReal.rpow_one]

/-- For any split law on the open unit interval, Theorem 1(1) identifies the radius at
frequency zero, bounds both radii at every real frequency, and controls the upper exponential
rate of the squared Hilbert–Schmidt norm in every positive dimension. -/
theorem spectral_radius_identity (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) :
    spectralRadius ℂ (transferOp 0 ν) =
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ∧
    (∀ t : ℝ, essRadius (transferOp t ν) ≤ max 1 (singularRadius ν)) ∧
    (∀ t : ℝ, spectralRadius ℂ (transferOp t ν) ≤
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν)) ∧
    ∀ (d : ℕ) [NeZero d],
      limsup (fun D : ℕ => hsNormSq (forestOp d ν D) ^ (1 / (D : ℝ))) atTop ≤
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ^ 2 := by
  obtain ⟨he,hess,hsp⟩ := spectral_identity ν hν
  refine ⟨he,hess,hsp,fun d _ => ?_⟩
  let r := max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν)
  have hn : r ≠ ∞ := ((he.ge.trans (radius_le_sqrt ν hν 0)).trans_lt ENNReal.ofReal_lt_top).ne
  have hr : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hn
  refine (rate_of_bounds (fun D => hsNormSq (forestOp d ν D)) ENNReal.toReal_nonneg
    (r:=r.toReal) ?_).trans_eq (congrArg (· ^ 2) hr)
  intro R hR
  exact hs_growth (ae_unit_of_prob hν) (hr.symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hR)).mpr hR)) d

end SpectralPhaseTransitionGeneralizedHermiteLaw
