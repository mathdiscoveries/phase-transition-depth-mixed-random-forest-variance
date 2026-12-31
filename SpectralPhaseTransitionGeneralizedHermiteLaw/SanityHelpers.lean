/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Main
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Congr
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestZero
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Noise
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Tilted
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Auxiliary calculations for the examples in Sanity
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw.Sanity

open SpectralPhaseTransitionGeneralizedHermiteLaw
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem half_unit : (Measure.dirac (1 / 2 : ℝ)) (Set.Ioo 0 1) = 1 := by
  rw [Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_of_mem half_mem]; rfl

theorem oneVec_ne_zero (d : ℕ) : oneVec d ≠ 0 := by
  intro h
  have := norm_oneVec d
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem half_singular : (Measure.dirac (1 / 2 : ℝ)).singularPart volume = Measure.dirac (1 / 2) :=
  Measure.singularPart_eq_self.2 (mutuallySingular_dirac _ _)

/-- The Hilbert space `ℓ²(ℕ)`, used to test the essential spectrum. -/
abbrev SeqSpace : Type := lp (fun _ : ℕ => ℂ) 2

theorem seqSpace_id : ¬ IsCompactOperator (id : SeqSpace → SeqSpace) := by
  rw [isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)]
  intro h
  have h1 := (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ SeqSpace)).orthonormal.linearIndependent
  exact Infinite.not_finite h1.finite

theorem sqrt_half : √(1 / 2) = √2 / 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem fifth_prob_unit : (Measure.dirac (1 / 5 : ℝ)) (Set.Ioo 0 1) = 1 := by
  rw [Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_of_mem (by constructor <;> norm_num)]; rfl

theorem sqrt_two_inv_ne : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero]; positivity

theorem wold_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (c : ℝ) (r : ℕ) (h : E) :
    (1 - ((c : ℂ) • (1 : E →L[ℂ] E)) * ((c : ℂ) • (1 : E →L[ℂ] E)).adjoint)
      ((((c : ℂ) • (1 : E →L[ℂ] E)).adjoint ^ r) h) = ((1 - c ^ 2) * c ^ r : ℂ) • h := by
  have h1 : ((c : ℂ) • (1 : E →L[ℂ] E)).adjoint = (c : ℂ) • (1 : E →L[ℂ] E) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one]
    congr 1
    exact Complex.conj_ofReal c
  have h2 : ((c : ℂ) • (1 : E →L[ℂ] E)) ^ r = ((c : ℂ) ^ r) • (1 : E →L[ℂ] E) := by
    rw [smul_pow, one_pow]
  rw [h1, h2]
  change (c : ℂ) ^ r • h - (c : ℂ) • ((c : ℂ) • ((c : ℂ) ^ r • h)) = _
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1; ring

theorem seedFun_eq_ofReal (p : ℝ × ℝ) : ∃ r : ℝ, 0 ≤ r ∧ seedFun p = r := by
  unfold seedFun
  split_ifs
  · exact ⟨_, by positivity, rfl⟩
  · exact ⟨0, le_rfl, by simp⟩

theorem rootMultiplicity_one' (A : ℝ) : (1 : ℝ[X]).rootMultiplicity A = 0 :=
  rootMultiplicity_eq_zero (by simp)

end SpectralPhaseTransitionGeneralizedHermiteLaw.Sanity
