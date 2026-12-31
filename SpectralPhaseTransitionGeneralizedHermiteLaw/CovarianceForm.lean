/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Moments
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Covariance bounds and the quadratic form in the mean direction
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open Matrix
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

theorem covariance_action (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (x : Fin d → ℝ)
    (i : Fin d) :
    (covMatrix d ν *ᵥ x) i =
      (varLog ν + meanLog ν ^ 2) / d * x i - (meanLog ν / d) ^ 2 * ∑ j, x j := by
  simp [mulVec,dotProduct,covariance_entry hν,sub_mul,ite_mul,Finset.sum_sub_distrib,
    Finset.mul_sum]

theorem covariance_constant (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (c : ℝ) :
    covMatrix d ν *ᵥ (fun _ => c) = fun _ => varLog ν / d * c := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  funext i
  rw [covariance_action hν]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- Retain a quantitative lower bound for the Gaussian integral. -/
theorem covariance_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (x : Fin d → ℝ) :
    varLog ν / d * (∑ j, x j ^ 2) ≤ x ⬝ᵥ (covMatrix d ν *ᵥ x) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have h : (∑ j, x j)^2 ≤ (d:ℝ) * (∑ j, x j ^ 2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) x
  calc
    _ = (varLog ν + meanLog ν ^ 2) / d * (∑ j, x j ^ 2) -
        (meanLog ν / d)^2 * (d * (∑ j, x j ^ 2)) := by field_simp; ring
    _ ≤ (varLog ν + meanLog ν ^ 2) / d * (∑ j, x j ^ 2) -
        (meanLog ν / d)^2 * (∑ j, x j)^2 := by gcongr
    _ = _ := by
      rw [dotProduct, sq (∑ j, x j), ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [covariance_action hν]; ring

theorem covariance_posDef (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) (d : ℕ) [NeZero d] :
    (covMatrix d ν).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [covariance_entry hν,eq_comm]
  intro x hx
  rw [star_trivial]
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (mul_pos (div_pos (varLog_pos hν hne) hd)
    (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩))
      (covariance_bound hν x)

theorem covariance_inverse_mean (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) (d : ℕ) [NeZero d] :
    (covMatrix d ν)⁻¹ *ᵥ (fun _ => meanLog ν / d) = (fun _ => meanLog ν / varLog ν) ∧
    (fun _ => meanLog ν / d) ⬝ᵥ ((covMatrix d ν)⁻¹ *ᵥ (fun _ => meanLog ν / d)) =
      meanLog ν ^ 2 / varLog ν := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hv := varLog_pos hν hne
  have hu : IsUnit (covMatrix d ν).det := by
    rw [isUnit_iff_ne_zero,covariance_det hν]; positivity
  have he := covariance_constant (d := d) hν (meanLog ν / varLog ν)
  rw [show varLog ν / d * (meanLog ν / varLog ν) = meanLog ν / d by field_simp] at he
  have hi := congrArg (fun v => (covMatrix d ν)⁻¹ *ᵥ v) he
  rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec] at hi
  refine ⟨hi.symm,?_⟩
  rw [← hi,dotProduct]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp



/-- Identify the exceptional split for the Gaussian approximation. -/
theorem varLog_zero_iff (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    varLog ν = 0 ↔ ν = Measure.dirac (1/2) := by
  constructor
  · intro h
    by_contra hn
    exact (varLog_pos hν hn).ne' h
  intro h
  have := isProbabilityMeasure_tiltedLaw hν
  have hl : ∀ᵐ p ∂tiltedLaw ν, p.2 = (1/2:ℝ) := by
    let S := {p : ℝ × ℝ | p.2 ≠ 1/2}
    have hS : MeasurableSet S := (measurableSet_eq_fun measurable_snd measurable_const).compl
    rw [ae_iff]
    change tiltedLaw ν S = 0
    rw [← lintegral_indicator_one hS,lintegral_tiltedLaw _ (measurable_one.indicator hS),h,
      lintegral_dirac,lintegral_dirac]
    norm_num [S,Set.indicator_apply]
  have he : (fun p : ℝ × ℝ => -Real.log p.2) =ᵐ[tiltedLaw ν] fun _ => -Real.log (1/2) :=
    hl.mono fun p hp => by simp [hp]
  rw [varLog,variance_congr he,variance_eq_sub (memLp_const _)]
  simp


end SpectralPhaseTransitionGeneralizedHermiteLaw
