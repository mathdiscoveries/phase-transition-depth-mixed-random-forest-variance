/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LogCharacteristic
public import SpectralPhaseTransitionGeneralizedHermiteLaw.SeedFourier

/-!
# Fourier transform of a single split
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open MeasureTheory.Measure

theorem transform_translate (g : ℝ × ℝ → ℂ) (t u : ℝ) {l : ℝ} (hl : 0 < l) :
    (∫ s : ℝ, Complex.exp (-Complex.I * t * s) *
      ((((√l)⁻¹:ℝ):ℂ) * g (u,s+Real.log l))) =
      (l:ℂ)^(-(1/2) + Complex.I*t : ℂ) * stripFourier g t u := by
  have hc : (l:ℂ)^(-(1/2) + Complex.I*t : ℂ) =
      (((√l)⁻¹:ℝ):ℂ) * Complex.exp (t * (Real.log l : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne')
    rw [← childPhase,child_phase_exp hl,← mul_assoc _ (((√l)⁻¹:ℝ):ℂ),
      ← Complex.ofReal_mul l,show l * (√l)⁻¹ = √l by field_simp; rw [Real.sq_sqrt hl.le]]
  rw [hc,stripFourier,← integral_add_right_eq_self
    (fun s : ℝ => Complex.exp (-Complex.I * t * s) * g (u,s)) (Real.log l),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [mul_assoc _ (Complex.exp _),← mul_assoc (Complex.exp _) (Complex.exp _),← Complex.exp_add,
    Complex.ofReal_add]
  ring_nf

theorem transform_split (g : ℝ × ℝ → ℂ) (t x : ℝ) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    (∫ s : ℝ, Complex.exp (-Complex.I * t * s) * stripValue g (x,s) v) =
      branchValue t (stripFourier g t) x v := by
  rcases lt_trichotomy x v with h|h|h
  · simp only [stripValue,branchValue,h,not_lt_of_ge h.le,ite_true,ite_false,add_zero]
    exact transform_translate g t _ hv.1
  · simp [stripValue,branchValue,h]
  · simp only [stripValue,branchValue,h,not_lt_of_ge h.le,ite_true,ite_false,zero_add]
    exact transform_translate g t _ (sub_pos.mpr hv.2)


end SpectralPhaseTransitionGeneralizedHermiteLaw
