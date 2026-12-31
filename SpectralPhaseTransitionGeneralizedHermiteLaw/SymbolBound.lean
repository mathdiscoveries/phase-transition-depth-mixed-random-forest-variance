/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LogScaling
public import SpectralPhaseTransitionGeneralizedHermiteLaw.LogLoss

/-!
# Uniform local Gaussian domination after averaging the axes
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

theorem symbol_jensen (ν : Measure ℝ) (x : Fin d → ℝ) :
    ‖logSymbol ν x‖ ^ 2 ≤ (∑ i, ‖charFun (logLengthLaw ν) (x i)‖ ^ 2) / (d:ℝ) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  let z := fun i => charFun (logLengthLaw ν) (x i)
  have h : ‖∑ i, z i‖ ^ 2 ≤ (d:ℝ) * ∑ i, ‖z i‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => ‖z i‖)
  rw [logSymbol,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,inv_pow]
  field_simp
  exact h

theorem symbol_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) (d : ℕ) [NeZero d] :
    ∀ᶠ x : Fin d → ℝ in 𝓝 0, ‖logSymbol ν x‖ ^ 2 ≤
      Real.exp (-(varLog ν / 2 / d) * ∑ i, x i ^ 2) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have h (i : Fin d) : ∀ᶠ x : Fin d → ℝ in 𝓝 0,
      ‖charFun (logLengthLaw ν) (x i)‖ ^ 2 ≤ 1 - varLog ν / 2 * x i^2 :=
    by
      have ht : Tendsto (fun x : Fin d → ℝ => x i) (𝓝 0) (𝓝 0) := (continuous_apply i).tendsto _
      exact ht.eventually (logLength_bound hν hne)
  filter_upwards [eventually_all.mpr h] with x hx
  refine (symbol_jensen ν x).trans (le_trans ?_ (Real.add_one_le_exp _))
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hx i)) hd.le).trans_eq ?_
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp
  ring

omit [IsProbabilityMeasure ν] [NeZero d] in
theorem symbol_scaled_bound (x : Fin d → ℝ) {D : ℕ} (hD : 0 < D)
    (h : ‖logSymbol ν ((√D)⁻¹ • x)‖ ^ 2 ≤
      Real.exp (-(varLog ν / 2 / d) * ∑ i, (((√D)⁻¹ • x) i)^2)) :
    (‖logSymbol ν ((√D)⁻¹ • x)‖ ^ 2)^D ≤
      ∏ i, Real.exp (-(varLog ν / 2 / d) * (x i)^2) := by
  refine (pow_le_pow_left₀ (sq_nonneg _) h D).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_sum]
  congr 1
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp


end SpectralPhaseTransitionGeneralizedHermiteLaw
