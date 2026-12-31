/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LocalVector
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Uniform geometric bounds on compact frequency sets
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure

/-- Divide the exponent into blocks of a single contracting length. -/
theorem block_power (T : E →L[ℂ] E) {R B : ℝ} (hR : 1 ≤ R)
    (hB : 1 ≤ B) (ht : ‖T‖ ≤ B) {p : ℕ} (hp : 0 < p) (hb : ‖T^p‖ ≤ R^p) (n : ℕ) :
    ‖T^n‖ ≤ B^p * R^n := by
  have : Nontrivial E := ⟨unitOne,0,fun h => one_ne_zero (α := ℂ) (spatialMass_unit.symm.trans (by rw [h,map_zero]))⟩
  have hq : ‖T^(n%p)‖ ≤ B^p := by
    apply (norm_pow_le T _).trans
    exact (pow_le_pow_left₀ (norm_nonneg _) ht _).trans
      (pow_le_pow_right₀ hB (Nat.mod_lt n hp).le)
  have hr : 0 ≤ R := zero_le_one.trans hR
  calc
    _ = ‖T^(n%p) * (T^p)^(n/p)‖ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≤ ‖T^(n%p)‖ * ‖(T^p)^(n/p)‖ := norm_mul_le _ _
    _ ≤ B^p * R^n := by
      refine mul_le_mul hq ?_ (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
      refine (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hb _).trans ?_)
      rw [← pow_mul]
      exact pow_le_pow_right₀ hR (Nat.mul_div_le n p)

theorem exists_block (T : E →L[ℂ] E) {R : ℝ} (hR : 0 < R)
    (hr : spectralRadius ℂ T < ENNReal.ofReal R) : ∃ p : ℕ, 0 < p ∧ ‖T^p‖ < R^p := by
  have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  obtain ⟨n,hn,hp⟩ := ((ht.eventually (gt_mem_nhds hr)).and (eventually_gt_atTop 0)).exists
  have h : ‖T^n‖ ^ (1 / (n:ℝ)) < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp hn
  have hh := pow_lt_pow_left₀ h (Real.rpow_nonneg (norm_nonneg _) _) hp.ne'
  rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _),
    one_div_mul_cancel (by positivity : (n:ℝ) ≠ 0),Real.rpow_one] at hh
  exact ⟨n,hp,hh⟩

theorem compact_powers {T : ℝ → E →L[ℂ] E} (ht : Continuous T)
    {s : Set ℝ} (hs : IsCompact s) {R : ℝ} (hR : 1 ≤ R)
    (hr : ∀ x ∈ s, spectralRadius ℂ (T x) < ENNReal.ofReal R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ s, ∀ n : ℕ, ‖T x ^ n‖ ≤ C * R^n := by
  have hr' := zero_lt_one.trans_le hR
  refine hs.induction_on (p := fun u =>
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ u, ∀ n : ℕ, ‖T x ^ n‖ ≤ C * R^n)
    ⟨1,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro u v huv ⟨C,hC,h⟩
    exact ⟨C,hC,fun x hx => h x (huv hx)⟩
  · rintro u v ⟨C,hC,hc⟩ ⟨D,hD,hd⟩
    refine ⟨max C D,le_max_of_le_left hC,?_⟩
    rintro x (hx|hx) n
    · exact (hc x hx n).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    exact (hd x hx n).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  intro x hx
  obtain ⟨p,hp,hb⟩ := exists_block (T x) hr' (hr x hx)
  let B := ‖T x‖ + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (norm_nonneg _)
  have hu : ∀ᶠ y in 𝓝[s] x, ‖T y‖ < B ∧ ‖T y ^ p‖ < R^p :=
    ((ht.norm.continuousWithinAt).eventually (gt_mem_nhds (lt_add_one _))).and
      (((ht.pow p).norm.continuousWithinAt).eventually (gt_mem_nhds hb))
  exact ⟨_,hu,B^p,one_le_pow₀ hB,fun y hy => block_power (T y) hR hB hy.1.le hp hy.2.le⟩

theorem compact_remainder {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) {s : Set ℝ} (hs : IsCompact s)
    {R : ℝ} (hR : 1 < R) (hr : singularRadius ν < ENNReal.ofReal R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ s, ∀ n : ℕ, ‖massFree ν t ^ n‖ ≤ C * R^n :=
  compact_powers (massFree_continuous hν) hs hR.le fun t _ =>
    (massFree_radius hν t).trans_lt (max_lt (ENNReal.one_lt_ofReal.mpr hR) hr)


end SpectralPhaseTransitionGeneralizedHermiteLaw
