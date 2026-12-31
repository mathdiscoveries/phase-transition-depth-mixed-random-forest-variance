/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MomentGrowth
public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldDual
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Absolute summability of the Wold series for scattering
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem pow_rpow_swap {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (s : ℝ) :
    (x ^ n) ^ s = (x ^ s) ^ n := by
  rw [← Real.rpow_natCast_mul hx,mul_comm,Real.rpow_mul_natCast hx]

/-- Trade some of the time decay for summability in the wandering index. -/
theorem geometric_interpolation {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    {τ b C L : ℝ} (ht : τ ∈ Set.Ioo (0:ℝ) 1) (ho : u =O[atTop] fun n => τ ^ n)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (hC : 0 ≤ C) (hL : 0 < L)
    {f : ℕ → ℕ → ℝ} (hf : ∀ n r, 0 ≤ f n r) (h₁ : ∀ n r, f n r ≤ u n)
    (h₂ : ∀ n r, f n r ≤ C * L^n * b^r) :
    Summable (fun i : ℕ × ℕ => f i.1 i.2) := by
  have ht' := ht.1
  have hb' := hb.1
  have hc : Continuous (fun s : ℝ => τ^(1-s)*L^s) := by fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, τ^(1-s)*L^s < 1 :=
    (hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually
      (gt_mem_nhds (by simpa using ht.2))
  have he₀ : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have he₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨s,hs,hst,hsl⟩ := (he.and (he₀.and he₁)).exists
  have hs₀ : 0 < s := hst
  have hs₁ : 0 < 1-s := sub_pos.mpr hsl
  let w := fun n : ℕ => (u n)^(1-s) * (C*L^n)^s
  have hw : Summable w := by
    obtain ⟨A,hA⟩ := ho.bound
    refine summable_of_isBigO_nat (summable_geometric_of_lt_one (by positivity) hs)
      (IsBigO.of_bound (|A|^(1-s)*C^s) ?_)
    filter_upwards [hA] with n hn
    have hn' := hu n
    rw [Real.norm_of_nonneg hn',Real.norm_of_nonneg (by positivity)] at hn
    have hn'' := hn.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
    unfold w
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn' hn'' hs₁.le)
      (show 0 ≤ (C*L^n)^s by positivity)).trans_eq ?_
    rw [Real.mul_rpow (abs_nonneg A) (by positivity),Real.mul_rpow hC (by positivity),
      pow_rpow_swap ht'.le,pow_rpow_swap hL.le,mul_pow]
    ring
  have hw' : 0 ≤ w := by
    intro n
    have := hu n
    change 0 ≤ (u n)^(1-s) * (C*L^n)^s
    positivity
  have hr := summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one hb' hb.2 hs₀)
  apply Summable.of_nonneg_of_le (fun i => hf i.1 i.2) _ (hw.mul_of_nonneg hr hw'
    (fun n => pow_nonneg (Real.rpow_nonneg hb' s) n))
  rintro ⟨n,r⟩
  change f n r ≤ (u n)^(1-s) * (C*L^n)^s * (b^s)^r
  rw [mul_assoc,← pow_rpow_swap hb',← Real.mul_rpow (by positivity) (by positivity)]
  have hp := hf n r
  rcases hp.eq_or_lt with hz | hp'
  · rw [← hz]
    have := hu n
    positivity
  calc
    _ = (f n r)^(1-s) * (f n r)^s := by rw [← Real.rpow_add hp',sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hp (h₁ n r) hs₁.le)
      (Real.rpow_le_rpow hp (h₂ n r) hs₀.le) (by positivity) (Real.rpow_nonneg (hu n) _)

variable {a ε : ℝ} {g : ℝ → ℝ} {p : ℝ≥0∞}

theorem seed_summable (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2) :
    Summable (fun r => ‖woldCoeff a r gapSeed‖) := by
  have hf (n : ℕ) : vMoment 2 gapSeed ≤ ((2:ℝ≥0∞)^(2:ℝ)) * 1^n := by
    simpa using seed_moment (by norm_num : (0:ℝ) < 2)
  obtain ⟨b,C,L,hb,_,_,h⟩ := coeff_family_decay ha ha' (by norm_num : (1:ℝ) < 2)
    (by finiteness) ENNReal.one_ne_top (f:=fun _ => gapSeed) hf
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h 0)
    ((summable_geometric_of_lt_one hb.1 hb.2).mul_left (C*L^0))

theorem scatter_summable (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hs : growthFactor (mixLaw ε (Measure.dirac a) g) < √2 * ε) :
    Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (scatterTerm a ε g i.1)‖) := by
  have ha' := ((supercritical_iff a ε g ha hε hg).mp hs).1
  obtain ⟨τ,ht,ho⟩ := scatter_decay ha hε hg hp hgp hs
  obtain ⟨q,hq,K,R,hK,hR,hf⟩ := scatter_moments ha hε hg hp hgp
  obtain ⟨b,C,L,hb,hC,hL,h⟩ := coeff_family_decay ha ha' hq hK hR hf
  exact geometric_interpolation (fun n => norm_nonneg _) ht ho hb hC hL
    (f:=fun n r => ‖woldCoeff a r (scatterTerm a ε g n)‖)
    (fun _ _ => norm_nonneg _) (fun _ r => coeff_le_norm ha r _) h

end SpectralPhaseTransitionGeneralizedHermiteLaw
