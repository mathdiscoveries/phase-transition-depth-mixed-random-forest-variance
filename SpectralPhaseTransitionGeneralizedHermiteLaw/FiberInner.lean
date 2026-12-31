/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.FiberEstimate

/-!
# Scalar estimates for the two-depth Fourier pair
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open scoped ComplexConjugate
local notation "E" => Lp ℂ 2 unitMeasure
local notation "π" => Real.pi

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : ℝ → E}

theorem leading_bound (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (v : ℝ → E)
    (δ : ℝ) (n : ℕ) (t : ℝ) :
    ‖leadingFiber ν v δ n t‖ ≤ ‖leadingFiber ν v δ 0 t‖ := by
  have := logLength_probability hν
  unfold leadingFiber
  split
  · rw [pow_zero,one_smul,norm_smul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (MeasureTheory.norm_charFun_le_one t))
  · exact le_rfl

theorem inner_approx {f g : ℕ → E} {q L a : ℝ}
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hL : 0 ≤ L) (hf : ‖f 0‖ = a)
    (hg : ∀ n, ‖g n‖ ≤ ‖g 0‖) (he : ∀ n, ‖f n - g n‖ ≤ L*q^n*a) (m n : ℕ) :
    let K := (1+L+L)^2
    ‖inner ℂ (f m) (f n)‖ ≤ K*a^2 ∧
    ‖inner ℂ (f m) (f n) - inner ℂ (g m) (g n)‖ ≤ K*(q^m+q^n)*a^2 := by
  intro K
  let J := 1+L+L
  have hJ : L ≤ J := by unfold J; linarith
  have hj := hL.trans hJ
  have ha := (norm_nonneg _).trans_eq hf
  have hq' := hq.1
  have hu (n) : ‖g n‖ ≤ (1+L)*a := by
    have h := norm_sub_norm_le (g 0) (f 0)
    rw [norm_sub_rev] at h
    linarith [he 0,hg n]
  have hb (n) : ‖f n‖ ≤ J*a := by
    have h := (norm_sub_norm_le (f n) (g n)).trans (he n)
    have hl := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hL (pow_le_one₀ hq'.le hq.2.le (n:=n))) ha
    unfold J
    linarith [hu n]
  have hc (n) : ‖g n‖ ≤ J*a := (hu n).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hL) ha)
  have hd (n) : ‖f n - g n‖ ≤ J*q^n*a :=
    (he n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (by positivity)) ha)
  constructor
  · refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hb m) (hb n)
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    change _ = J^2 * a^2
    ring
  rw [← sub_add_sub_cancel _ (inner ℂ (f m) (g n)),← inner_sub_right,← inner_sub_left]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  refine (add_le_add (mul_le_mul (hb m) (hd n) (norm_nonneg _) (by positivity))
    (mul_le_mul (hd m) (hc n) (norm_nonneg _) (by positivity))).trans_eq ?_
  change _ = J^2 * (q^m+q^n) * a^2
  ring

theorem leading_pair (v : ℝ → E) (δ : ℝ) (m n : ℕ) (t : ℝ) :
    (2*π)⁻¹ • inner ℂ (leadingFiber ν v δ m t) (leadingFiber ν v δ n t) =
      (Metric.closedBall (0:ℝ) δ).indicator (axisMoment ν v m n) t := by
  have hm : spatialMass (seed_frequency_mem t).toLp = ∫ x, seedFrequency t x ∂unitMeasure :=
    (spatialMass_apply _).trans (integral_congr_ae (seed_frequency_mem t).coeFn_toLp)
  by_cases ht : t ∈ Metric.closedBall (0:ℝ) δ
  · rw [Set.indicator_of_mem ht,leadingFiber,leadingFiber,ite_eq_left ht,ite_eq_left ht,
      inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,norm_smul,hm,axisMoment,
      Complex.real_smul,map_pow]
    push_cast
    ring_nf; rfl
  · simp [leadingFiber,ht]

theorem normalized_pair (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (m n : ℕ) :
    let F := fun t => (2*π)⁻¹ • inner ℂ (normalizedFiber ν m t) (normalizedFiber ν n t)
    Integrable F ∧ (∫ t, F t) = axisOverlap ν m n := by
  let z := (growthFactor ν:ℂ)⁻¹
  intro F
  have hf : F = fun t => (z^m * z^n) * fiberPair ν m n t := by
    funext t
    simp only [F,z,normalizedFiber,inner_smul_left,inner_smul_right,map_pow,map_inv₀,
      Complex.conj_ofReal,fiberPair,Complex.real_smul]
    ring
  obtain ⟨hi,he⟩ := fiberPair_integral hν m n
  rw [hf,integral_const_mul,he]
  exact ⟨hi.const_mul _,rfl⟩


end SpectralPhaseTransitionGeneralizedHermiteLaw
