/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CircleRecurrence
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Rodrigues
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Saturation

/-!
# Legendre evaluation of the unmixed pure-atom circle integral
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Identify the plain circle constant by matching initial values and recurrences. -/
theorem atomForm_legendre (n : ℕ) : atomForm (n+1) 1 = (legendrePoly n).eval 3 := by
  have h1 : atomForm 1 1 = 1 := by simpa using atom_candidate 0
  induction n using Nat.twoStepInduction with
  | zero => simpa [legendre_zero] using h1
  | one =>
    have h := circle_recurrence 0
    norm_num [h1] at h
    simpa [legendre_one] using h
  | more n h₀ h₁ =>
    have h := circle_recurrence (n+1)
    rw [h₁,h₀,Nat.cast_add,Nat.cast_one] at h
    apply mul_left_cancel₀ (show (n+2:ℝ) ≠ 0 by positivity)
    rw [legendre_recurrence]
    linarith

/-- The constant at zero extra depths and its comparison to the saturated value. -/
theorem atom_constants (d : ℕ) [NeZero d] :
    mixMin (atomForm d) 1 0 = (legendrePoly (d - 1)).eval 3 ∧
    (∀ k : ℕ, d - 1 ≤ k →
      mixMin (atomForm d) 1 k = 2 ^ (d - 1) ∧ IsMixMinimizer (atomForm d) 1 k ((2 - X) ^ (d - 1))) ∧
    (2 ≤ d → (2 : ℝ) ^ (d - 1) < (legendrePoly (d - 1)).eval 3) ∧
    (d = 1 → (2 : ℝ) ^ (d - 1) = (legendrePoly (d - 1)).eval 3) := by
  have he := atomForm_legendre (d-1)
  rw [Nat.sub_add_cancel (NeZero.pos d)] at he
  refine ⟨by rw [mixMin_zero,he], fun k hk => ?_, ?_, ?_⟩
  · obtain ⟨h,h',_⟩ := atom_limit_saturation d k hk
    exact ⟨h,h'⟩
  · rw [← he]
    exact atom_strict_improvement d
  · intro hd
    simp [hd,legendre_zero]

end SpectralPhaseTransitionGeneralizedHermiteLaw
