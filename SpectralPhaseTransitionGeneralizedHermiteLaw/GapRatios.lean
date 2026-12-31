/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapScale

/-!
# Variance comparisons from leading terms with possibly different root orders
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {d : ℕ} [NeZero d] {ν : Measure ℝ}

theorem gap_ratio (hA : 1 < growthFactor ν) {d i j : ℕ} {a b : ℝ} {f g : ℕ → ℝ}
    (hf : f ~[atTop] fun D => a * gapScale d ν i D)
    (hg : g ~[atTop] fun D => b * gapScale d ν j D) :
    (fun D => f D / g D) ~[atTop] fun D : ℕ => a / b * (D : ℝ) ^ (-((i : ℝ) - j)) := by
  apply (hf.div hg).congr_right
  filter_upwards [eventually_gt_atTop 0] with D hD
  rw [Pi.div_apply, ← gapScale_ratio hA d i j hD, div_mul_div_comm]

/-- Compare the two baselines in the gap phase once their leading terms are known. -/
theorem gain_of_equivalents [IsProbabilityMeasure ν]
    (hA : 1 < growthFactor ν) (hc : 0 < gapConst ν) (hb : 0 < gapBase d ν)
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1)
    (hk : (fun D => depthVar d ν D k H) ~[atTop] fun D =>
      gapAmplitude d ν k m H * gapScale d ν (k + m) D)
    (h0 : (fun D => depthVar d ν D 0 H) ~[atTop] fun D =>
      gapAmplitude d ν 0 m H * gapScale d ν (0 + m) D)
    (h1 : (fun D => depthVar d ν D 0 1) ~[atTop] fun D =>
      gapAmplitude d ν 0 0 1 * gapScale d ν (0 + 0) D) :
    ((fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 H) ~[atTop] fun D : ℕ =>
      hermiteConst k m / hermiteConst 0 m * (gapConst ν / D) ^ k) ∧
    (fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 1) =Θ[atTop] fun D : ℕ =>
      (D : ℝ) ^ (-((k : ℝ) + m)) := by
  constructor
  · apply (gap_ratio hA hk h0).congr_right
    filter_upwards [eventually_gt_atTop 0] with D hD
    have hp : 0 < (D : ℝ) := by exact_mod_cast hD
    obtain ⟨_, _, _, hn⟩ := leadValue_factorization hA hH rfl
    rw [Nat.cast_add, zero_add, add_sub_cancel_right, Real.rpow_neg hp.le, Real.rpow_natCast,
      gapAmplitude, gapAmplitude, zero_add, pow_add, div_pow]
    field_simp
  · apply (gap_ratio hA hk h1).trans_isTheta
    have hn := div_pos (gapAmplitude_pos hA hc hb k m hH)
      (gapAmplitude_pos hA hc hb 0 0 (H := 1) (by simp))
    apply (isTheta_const_mul_left hn.ne').mpr
    simp only [Nat.cast_add, Nat.cast_zero, zero_add, sub_zero]
    exact isTheta_refl _ _

/-- Reduce the fixed-weight criterion and price to one optimized equivalent and
the single-depth equivalents for products with admissible polynomials. -/
theorem fixed_of_equivalents [IsProbabilityMeasure ν]
    (hA : 1 < growthFactor ν) (hc : 0 < gapConst ν) (hb : 0 < gapBase d ν)
    (k m : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) (hm : H.rootMultiplicity (growthFactor ν) = m)
    (hk : (fun D => depthVar d ν D k H) ~[atTop] fun D =>
      gapAmplitude d ν k m H * gapScale d ν (k + m) D)
    (h0 : ∀ P : ℝ[X], P.eval 1 = 1 → ∀ s, P.rootMultiplicity (growthFactor ν) = s →
      (fun D => depthVar d ν D 0 P) ~[atTop] fun D =>
        gapAmplitude d ν 0 s P * gapScale d ν (0 + s) D) :
    (∀ q ∈ admissible k,
      ((fun D : ℕ => forestVar d ν D (H * q)) =O[atTop] fun D : ℕ =>
          growthFactor ν ^ (2 * D) * (D : ℝ) ^ (-(d : ℝ) / 2 - k - m)) ↔
        q = rootFactor (growthFactor ν) ^ k) ∧
    rootFactor (growthFactor ν) ^ k ∈ admissible k ∧
    Tendsto (fun D : ℕ =>
        forestVar d ν D (H * rootFactor (growthFactor ν) ^ k) / depthVar d ν D k H) atTop
      (𝓝 (((2 * k + 2 * m - 1)‼ : ℝ) / hermiteConst k m)) := by
  have ha := root_power_admissible hA k
  have had : rootFactor (growthFactor ν) ^ k ∈ admissible k := ⟨ha.1.le, ha.2⟩
  have he (q) (hq : q ∈ admissible k) : (H * q).eval 1 = 1 := by
    rw [eval_mul, hH, hq.2, one_mul]
  simp only [depthVar, mixMin_zero, zero_add] at h0
  obtain ⟨hr, hl⟩ := leadValue_mul_root_power hA hH k
  rw [hm] at hr
  have hp := h0 _ (he _ had) _ hr
  have hs : (fun D : ℕ => growthFactor ν ^ (2 * D) *
      (D : ℝ) ^ (-(d : ℝ) / 2 - k - m)) = gapScale d ν (k + m) := by
    funext D
    rw [gapScale, Nat.cast_add, sub_add_eq_sub_sub]
  rw [hs]
  refine ⟨?_, had, ?_⟩
  · intro q hq
    constructor
    · intro h
      apply maximal_vanishing hA hq
      by_contra! hlt
      have hn : H * q ≠ 0 := by
        intro hz
        simpa [hz] using he q hq
      have hm' : (H * q).rootMultiplicity (growthFactor ν) = q.rootMultiplicity (growthFactor ν) + m :=
        by rw [rootMultiplicity_mul hn, hm, add_comm]
      have hx := (h0 _ (he q hq) _ hm').isBigO_symm.trans h
      exact gapScale_strict hA d (Nat.add_lt_add_right hlt m)
        (((isTheta_refl _ _).const_mul_left (gapAmplitude_pos hA hc hb 0 _ (he q hq)).ne').2.trans hx)
    · rintro rfl
      exact hp.trans_isBigO ((isBigO_refl _ _).const_mul_left _)
  · apply IsEquivalent.tendsto_const
    apply (gap_ratio hA hp hk).congr_right
    filter_upwards with D
    obtain ⟨_, _, _, hn⟩ := leadValue_factorization hA hH rfl
    simp only [Function.const_apply, sub_self, neg_zero, Real.rpow_zero, mul_one,
      gapAmplitude, hl, hermiteConst_zero_left, mul_add, zero_add]
    field_simp

end SpectralPhaseTransitionGeneralizedHermiteLaw
