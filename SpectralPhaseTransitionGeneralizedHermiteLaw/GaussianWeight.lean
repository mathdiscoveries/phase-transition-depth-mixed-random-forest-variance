/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.TransverseGaussian

/-!
# Integrable polynomial weights for the local Gaussian estimate
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open Real (exp)
variable {d : ℕ} [NeZero d]

theorem gaussian_weight {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : Fin d → ℝ => ‖x‖ ^ n * ∏ i, exp (-b * (x i)^2)) := by
  let f := fun t : ℝ => (1 + ‖t‖^n) * exp (-b * t^2)
  have hf : Integrable f := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s:=(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n])).norm
    simp only [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    simpa only [f,add_mul,one_mul,Pi.add_def] using (integrable_exp_neg_mul_sq hb).add h
  refine (Integrable.fintype_prod (f:=fun _ : Fin d => f)
    (μ:=fun _ => volume) (fun _ => hf)).mono' (by fun_prop) ?_
  filter_upwards with x
  simp only [f,Finset.prod_mul_distrib]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  obtain ⟨i,hi⟩ := (IsGreatest.pi_norm x).1
  rw [← hi,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun j _ =>
      le_add_of_nonneg_right (by positivity)))


end SpectralPhaseTransitionGeneralizedHermiteLaw
