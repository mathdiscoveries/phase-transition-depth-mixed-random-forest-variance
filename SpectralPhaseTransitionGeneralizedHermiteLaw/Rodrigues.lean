/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Defs

/-!
# The three-term recurrence from Rodrigues’ formula
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Derivative used in each step of the Legendre recurrence. -/
theorem rod_derivative (n : ℕ) :
    derivative ((X^2-1 : ℝ[X])^(n+1)) =
      C (2*(n+1:ℝ)) * ((X^2-1)^n * X) := by
  rw [derivative_pow_succ]
  simp [derivative_pow]
  ring

theorem rod_aux (n : ℕ) (x : ℝ) :
    (n+2:ℝ) * (derivative^[n] ((X^2-1 : ℝ[X])^(n+1))).eval x =
      x * (derivative^[n+1] ((X^2-1 : ℝ[X])^(n+1))).eval x -
        2*(n+1:ℝ) * (derivative^[n] ((X^2-1 : ℝ[X])^n)).eval x := by
  let Q : ℝ[X] := X^2-1
  have he : derivative (Q^(n+1)) * X = C (2*(n+1:ℝ)) * (Q^(n+1) - -(Q^n)) := by
    unfold Q
    rw [rod_derivative,pow_succ]
    ring
  have h := congrArg (fun p : ℝ[X] => (derivative^[n] p).eval x) he
  have hneg : derivative^[n] (-(Q^n)) = -(derivative^[n] (Q^n)) :=
    iterate_map_neg derivative n _
  rw [iterate_derivative_derivative_mul_X,iterate_derivative_C_mul,
    iterate_derivative_sub,hneg,eval_add,eval_mul,eval_X,eval_smul,nsmul_eq_mul,
    eval_mul,eval_C,eval_sub,eval_neg] at h
  unfold Q at h
  linarith

theorem rod_step (n : ℕ) (x : ℝ) :
    (derivative^[n+2] ((X^2-1 : ℝ[X])^(n+2))).eval x =
      2*(2*(n:ℝ)+3)*x*(derivative^[n+1] ((X^2-1 : ℝ[X])^(n+1))).eval x -
      4*(n+1:ℝ)^2*(derivative^[n] ((X^2-1 : ℝ[X])^n)).eval x := by
  rw [Function.iterate_succ_apply, rod_derivative, iterate_derivative_C_mul,
    iterate_derivative_mul_X,Nat.add_sub_cancel,eval_mul,eval_C,eval_add,eval_mul,
    eval_X,eval_smul,nsmul_eq_mul,Nat.cast_succ]
  linear_combination 2*((n:ℝ)+1) * rod_aux n x

theorem legendre_recurrence (n : ℕ) (x : ℝ) :
    (n+2:ℝ) * (legendrePoly (n+2)).eval x =
      (2*(n:ℝ)+3)*x*(legendrePoly (n+1)).eval x - (n+1:ℝ)*(legendrePoly n).eval x := by
  simp only [legendrePoly,eval_mul,eval_C]
  rw [rod_step]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (2:ℝ)]
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem legendre_zero (x : ℝ) : (legendrePoly 0).eval x = 1 := by simp [legendrePoly]

theorem legendre_one (x : ℝ) : (legendrePoly 1).eval x = x := by
  simp [legendrePoly,derivative_pow]

theorem legendre_three_values :
    (legendrePoly 0).eval 3 = 1 ∧ (legendrePoly 1).eval 3 = 3 ∧ (legendrePoly 2).eval 3 = 13 ∧
    (legendrePoly 3).eval 3 = 63 := by
  have h := legendre_recurrence 0 3
  have h' := legendre_recurrence 1 3
  norm_num [legendre_zero, legendre_one] at h h'
  exact ⟨legendre_zero _,legendre_one _, by linarith, by linarith⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
