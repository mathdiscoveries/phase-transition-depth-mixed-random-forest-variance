/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Angles

/-!
# The transverse symbol and its global Gaussian bound
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal

variable {r : ℕ}

/-- Mean of unit phases, the first angle being zero. -/
noncomputable def transverse (φ : Fin r → ℝ) : ℂ :=
  (1 + ∑ i, Complex.exp (φ i * Complex.I)) / ((r:ℂ)+1)

/-- Sum of the losses in the real parts of the r displaced phases. -/
noncomputable def phaseLoss (φ : Fin r → ℝ) := ∑ i, (1 - Real.cos (φ i))

theorem transverse_continuous : Continuous (transverse (r:=r)) := by
  unfold transverse
  fun_prop

theorem transverse_zero : transverse (0 : Fin r → ℝ) = 1 := by
  have h : (r:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  simp [transverse,add_comm (1:ℂ),div_self h]

theorem transverse_square (φ : Fin r → ℝ) :
    ‖transverse φ‖ ^ 2 = (((r:ℝ)+1-phaseLoss φ) ^ 2 + (∑ i, Real.sin (φ i)) ^ 2) /
      (r+1:ℝ)^2 := by
  have h : ‖(r:ℂ) + 1‖ = (r:ℝ) + 1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [transverse,norm_div,div_pow,h,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [phaseLoss,Finset.sum_sub_distrib,Complex.re_sum,Complex.im_sum,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  ring

theorem phaseLoss_le (φ : Fin r → ℝ) :
    (r+1:ℝ)^2 * ‖transverse φ‖^2 ≤ (r+1:ℝ)^2 - 2 * phaseLoss φ := by
  let z := ∑ i, Complex.exp (φ i * Complex.I)
  have hz : ‖z‖ ≤ (r:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp
  have he : ‖z‖^2 = ((r:ℝ) - phaseLoss φ)^2 + (∑ i, Real.sin (φ i))^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [z,phaseLoss,Finset.sum_sub_distrib,Complex.re_sum,Complex.im_sum,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    ring
  have hb := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [he] at hb
  rw [transverse_square,mul_div_cancel₀ _ (by positivity : ((r:ℝ)+1)^2 ≠ 0)]
  nlinarith

theorem transverse_bound {φ : Fin r → ℝ} (hφ : φ ∈ phaseBox r) :
    ‖transverse φ‖ ^ 2 ≤ Real.exp (-(4 / Real.pi^2 / ((r:ℝ)+1)^2) * ∑ i, (φ i)^2) := by
  have he : 2 / Real.pi^2 * ∑ i, (φ i)^2 ≤ phaseLoss φ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hφ i (Set.mem_univ _)
    exact le_sub_comm.mp (Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hi.1.le,hi.2⟩))
  apply le_trans _ (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((r:ℝ)+1)^2)
  refine (phaseLoss_le φ).trans ?_
  rw [mul_add, mul_one]
  have h : ((r:ℝ)+1)^2 * (-(4 / Real.pi^2 / ((r:ℝ)+1)^2) * ∑ i, (φ i)^2) =
      -2 * (2 / Real.pi^2 * ∑ i, (φ i)^2) := by
    field_simp
    ring
  rw [h]
  linarith

end SpectralPhaseTransitionGeneralizedHermiteLaw
