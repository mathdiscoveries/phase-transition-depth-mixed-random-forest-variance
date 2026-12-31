/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.RootExpansion
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Hermite

/-!
# Passing from scaled limits to ordinary polynomial coefficients
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem leading_limit (ν : Measure ℝ) (k m : ℕ) : limitCoeff ν k m k = 1 := by
  obtain ⟨hm,hd⟩ := hermite_monic k m
  have he := hm.coeff_natDegree
  rw [hd] at he
  simp [limitCoeff,he]

theorem scale_limit (k : ℕ) (i : Fin (k+1)) :
    Tendsto (fun D : ℕ => (D : ℝ) ^ (-(k:ℝ) / 2) * (√D) ^ (i:ℕ)) atTop
      (𝓝 (if i = Fin.last k then (1:ℝ) else 0)) := by
  have he : (fun D : ℕ => (D : ℝ) ^ (-(k:ℝ) / 2) * (√D) ^ (i:ℕ)) =ᶠ[atTop]
      (fun D : ℕ => (D : ℝ) ^ (-(((k:ℝ) - (i:ℕ))/2))) := by
    filter_upwards [eventually_gt_atTop 0] with D hD
    have hp : 0 < (D:ℝ) := by exact_mod_cast hD
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    ring
  apply Tendsto.congr' he.symm
  split_ifs with hi
  · subst i
    simp
  have hlt : (i:ℕ) < k := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
    (fun h => hi (Fin.ext h))
  have h : (↑(i:ℕ):ℝ) < k := by exact_mod_cast hlt
  exact (tendsto_rpow_neg_atTop (half_pos (sub_pos.mpr h))).comp tendsto_natCast_atTop_atTop

/-- Only the highest scaled term contributes to the unscaled limit in Theorem 1(2)(b). -/
theorem unscale_limit (ν : Measure ℝ) (k m : ℕ) (q : ℕ → ℝ[X]) (a : ℕ → Fin (k+1) → ℝ)
    (he : ∀ D : ℕ, 1 ≤ D → q D = C ((D : ℝ) ^ (-(k : ℝ) / 2)) *
        ∑ j : Fin (k + 1), C (a D j) * (C √D * rootFactor (growthFactor ν)) ^ (j : ℕ))
    (ha : ∀ j : Fin (k+1), Tendsto (fun D => a D j) atTop (𝓝 (limitCoeff ν k m j))) (n : ℕ) :
    Tendsto (fun D => (q D).coeff n) atTop
      (𝓝 ((rootFactor (growthFactor ν) ^ k).coeff n)) := by
  let p := rootFactor (growthFactor ν)
  let c := fun i : Fin (k+1) => (p^(i:ℕ)).coeff n
  have h := tendsto_finsetSum Finset.univ fun i _ => ((scale_limit k i).mul (ha i)).mul_const (c i)
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Fin.val_last,
    leading_limit] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop 1] with D hD
  rw [he D hD,Finset.mul_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  simp only [c,p,mul_pow,← map_pow,coeff_C_mul]
  ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
