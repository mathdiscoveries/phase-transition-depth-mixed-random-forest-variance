/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.SuperGrowth
public import SpectralPhaseTransitionGeneralizedHermiteLaw.DensityTail

/-!
# Balancing the density truncation against spectral growth
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} {p : ℝ≥0∞}

theorem strip_cut_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure) :
    ∃ K C t : ℝ, 0 < K ∧ 0 ≤ C ∧ 0 < t ∧ ∀ n : ℕ, ∀ M : ℝ, 0 < M →
      ‖stripOp (densityLaw g) ((stripOp ν ^ n) gapSeed)‖ ≤
        M * K * growthFactor ν ^ n + C * M^(-t) * ‖(stripOp ν ^ n) gapSeed‖ := by
  have := densityLaw_prob hg
  obtain ⟨K,hK,hk⟩ := strip_smooth hν
  obtain ⟨t,C,ht,hC,hc⟩ := density_tail hg hp hgp
  refine ⟨K,√2*C,t,hK,by positivity,ht,fun n M hM => ?_⟩
  obtain ⟨S,hS,hb,hm⟩ := hc M hM
  have hd (s : Set ℝ) : ∀ᵐ v ∂(densityLaw g).restrict s, v ∈ Set.Ioo (0:ℝ) 1 :=
    ae_restrict_of_ae (densityLaw_ae g)
  have he := strip_add (hd S) (hd Sᶜ)
  rw [Measure.restrict_add_restrict_compl hS] at he
  rw [he,add_apply]
  refine (norm_add_le _ _).trans (add_le_add (hk _ _ _ hM.le hb) ?_)
  refine ((stripOp _).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact (strip_norm_le (ae_iff.mp (hd Sᶜ))).trans (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _))

theorem balancing_rates {A R t : ℝ} (ha : 0 < A) (hr : A < R) (ht : 0 < t) :
    ∃ u B L : ℝ, 1 < u ∧ R < B ∧ 0 < L ∧ L < R ∧ u*A ≤ L ∧ u^(-t)*B ≤ L := by
  have hr' := ha.trans hr
  obtain ⟨u,hu,hu'⟩ := exists_between ((one_lt_div ha).mpr hr)
  have hp := zero_lt_one.trans hu
  have hv : 1 < u^t := Real.one_lt_rpow hu ht
  obtain ⟨B,hB,hB'⟩ := exists_between (lt_mul_of_one_lt_left hr' hv)
  refine ⟨u,B,max (u*A) (u^(-t)*B),hu,hB,lt_max_of_lt_left (by positivity),?_,
    le_max_left _ _,le_max_right _ _⟩
  rw [Real.rpow_neg hp.le,max_lt_iff,inv_mul_lt_iff₀ (by positivity)]
  exact ⟨(lt_div_iff₀ ha).mp hu',hB'⟩

theorem scatter_bound {a ε : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (he : ν = mixLaw ε (Measure.dirac a) g) (hs : growthFactor ν < √2 * ε) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ L < √2 * ε ∧ ∀ᶠ n : ℕ in atTop,
      ‖stripOp (densityLaw g) ((stripOp ν ^ n) gapSeed)‖ ≤ K * L^n := by
  have hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1 := he.symm ▸ mixed_atom_ae ha ε g
  obtain ⟨K,C,t,hK,hC,ht,hc⟩ := strip_cut_bound hν hg hp hgp
  have hA := zero_lt_one.trans (one_lt_growthFactor hν)
  obtain ⟨u,B,L,hu,hB,hL,hl,h₁,h₂⟩ := balancing_rates hA hs ht
  have hb := hA.trans (hs.trans hB)
  have hup := zero_lt_one.trans hu
  refine ⟨K+C*(√2*‖unitOne‖),L,by positivity,hL,hl,?_⟩
  filter_upwards [super_growth ha hε hg he hs hB] with n hn
  refine (hc n (u^n) (by positivity)).trans ?_
  rw [add_mul]
  apply add_le_add
  · rw [mul_comm _ K,mul_assoc,← mul_pow]
    gcongr
  · refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ C * (u^n)^(-t))).trans ?_
    rw [← Real.rpow_natCast_mul hup.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₂ n) (by positivity : 0 ≤ C*(√2*‖unitOne‖)))
    rw [mul_pow,← Real.rpow_mul_natCast hup.le,mul_comm (n:ℝ)]
    ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
