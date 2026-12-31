/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.RankOneGaussian
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Gaussian moments in the mean direction by translation
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open Real (exp)
open Matrix

/-- Extract moments without choosing a square root of the covariance matrix. -/
theorem moments_by_translation {E : Type} [MeasurableSpace E] {μ : Measure E}
    (q X : E → ℝ) (hq : Measurable q) {Z : ℝ} (hz : 0 < Z)
    (h : ∀ t : ℝ, (∫ x, exp (q x) * exp (t * X x) ∂μ) = Z * exp (t^2/2))
    (n : ℕ) :
    (∫ x, exp (q x) * X x ^ n ∂μ) =
      Z * iteratedDeriv n (fun t : ℝ => exp (t^2 / 2)) 0 := by
  let m := μ.withDensity fun x => ENNReal.ofReal (exp (q x))
  have he (g : E → ℝ) : (∫ x, g x ∂m) = ∫ x, exp (q x) * g x ∂μ := by
    unfold m
    rw [integral_withDensity_eq_integral_toReal_smul hq.exp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hm : mgf X m = fun t : ℝ => Z * exp (t^2/2) := by
    funext t
    rw [mgf,he,h]
  have hu : integrableExpSet X m = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    change Integrable (fun x => exp (t * X x)) m
    by_contra hn
    have ht := congrFun hm t
    rw [mgf,integral_undef hn] at ht
    exact (mul_pos hz (Real.exp_pos _)).ne ht
  have h0 : (0:ℝ) ∈ interior (integrableExpSet X m) := by simp [hu]
  have ht := iteratedDeriv_mgf_zero h0 n
  rw [he,hm,iteratedDeriv_const_mul_field] at ht
  exact ht.symm

theorem standard_moment_deriv (n : ℕ) :
    (∫ x : ℝ, exp (-x^2/2) * x ^ n) =
      √(2 * Real.pi) * iteratedDeriv n (fun t : ℝ => exp (t^2 / 2)) 0 := by
  refine moments_by_translation (μ:=volume) (fun x => -x^2/2) id (by fun_prop)
    (by positivity) ?_ n
  intro t
  have he (x : ℝ) : exp (-x^2/2) * exp (t * id x) =
      exp (-(1/2)*(x + -t)^2) * exp (t^2/2) := by
    rw [← Real.exp_add,← Real.exp_add,id_eq]
    congr 1
    ring
  simp_rw [he]
  rw [integral_mul_const,(gaussian_translate (by norm_num : (0:ℝ) < 1/2) (-t)).2,
    show Real.pi / (1/2) = 2 * Real.pi by ring]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

/-- Standardized sum of coordinates in the limiting Gaussian integral. -/
noncomputable def meanCoordinate (ν : Measure ℝ) (x : Fin d → ℝ) : ℝ :=
  √(2 * varLog ν) / d * ∑ i, x i



theorem mean_shift (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) (x : Fin d → ℝ) (t : ℝ) :
    let y := x + (fun _ => -t / √(2 * varLog ν));
    -(x ⬝ᵥ (covMatrix d ν *ᵥ x)) + t * meanCoordinate ν x =
      -(y ⬝ᵥ (covMatrix d ν *ᵥ y)) + t^2/2 := by
  have hv := varLog_pos hν hne
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  dsimp only
  rw [covariance_square hν,covariance_square hν,meanCoordinate]
  simp only [Pi.add_apply, add_sq (x _) _, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hs : √(2 * varLog ν) ^ 2 = 2 * varLog ν := Real.sq_sqrt (by positivity)
  have hp : 0 < √(2 * varLog ν) := by positivity
  generalize √(2 * varLog ν) = u at hs hp ⊢
  rw [show varLog ν = u ^ 2 / 2 by linarith]
  field_simp
  ring

theorem mean_moment (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) (d : ℕ) [NeZero d] (n : ℕ) :
    (∫ x : Fin d → ℝ, exp (-(x ⬝ᵥ (covMatrix d ν *ᵥ x))) * meanCoordinate ν x ^ n) =
      √Real.pi ^ d / √(covMatrix d ν).det / √(2 * Real.pi) *
        (∫ x : ℝ, exp (-x^2/2) * x ^ n) := by
  have hv := varLog_pos hν hne
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hdet : 0 < (covMatrix d ν).det := by rw [covariance_det hν]; positivity
  rw [standard_moment_deriv,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  let q : (Fin d → ℝ) → ℝ := fun x => -(x ⬝ᵥ (covMatrix d ν *ᵥ x))
  have hq : Measurable q := by
    unfold q
    simp_rw [covariance_square hν]
    fun_prop
  refine moments_by_translation (μ:=volume) q (meanCoordinate ν) hq (by positivity) ?_ n
  intro t
  let u : Fin d → ℝ := fun _ => -t / √(2 * varLog ν)
  have he (x : Fin d → ℝ) : exp (q x) * exp (t * meanCoordinate ν x) =
      exp (q (x+u)) * exp (t^2/2) := by
    rw [← Real.exp_add,← Real.exp_add]
    exact congrArg exp (mean_shift hν hne x t)
  simp_rw [he]
  rw [integral_mul_const,integral_add_right_eq_self (fun x => exp (q x)) u,
    covariance_integral hν hne]


end SpectralPhaseTransitionGeneralizedHermiteLaw
