/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.TransverseGaussian
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CovarianceForm

/-!
# Gaussian integral for the tilted log-length covariance via an auxiliary scalar
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial Matrix
open scoped ENNReal NNReal Nat
open Real (exp)

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem rankOne_square {b : ℝ} (hb : 0 < b) (w : ℝ) (x : Fin d → ℝ) (t : ℝ) :
    -(1 - d*w^2/b)*t^2 + (∑ i, -b * (x i + w/b*t)^2) =
      -(b * (∑ i, x i ^ 2) - w^2 * (∑ i, x i)^2) +
        -1 * (t + w * ∑ i, x i)^2 := by
  simp only [add_sq (x _) _,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul]
  field_simp
  ring

omit [NeZero d] in
theorem rankOne_integral {b : ℝ} (hb : 0 < b) (w : ℝ) (ha : 0 < 1 - d*w^2/b) :
    (∫ x : Fin d → ℝ, exp (-(b * (∑ i, x i ^ 2) - w^2 * (∑ i, x i)^2))) =
      √(Real.pi / (1 - d*w^2/b)) * √(Real.pi / b)^d / √Real.pi := by
  let a := 1 - d*w^2/b
  let F := fun (t : ℝ) (x : Fin d → ℝ) => exp (-a*t^2) * ∏ i, exp (-b*(x i+w/b*t)^2)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun t =>
      (gaussian_vector (r:=d) hb (w/b*t)).1.const_mul (exp (-a*t^2)),?_⟩
    have hn (t : ℝ) (x : Fin d → ℝ) : ‖Function.uncurry F (t,x)‖ = F t x :=
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    simp_rw [hn,F,integral_const_mul, (gaussian_vector (r:=d) hb _).2]
    exact (integrable_exp_neg_mul_sq ha).mul_const _
  let G := fun x : Fin d → ℝ => exp (-(b * (∑ i, x i ^ 2) - w^2 * (∑ i, x i)^2))
  have he (t : ℝ) (x : Fin d → ℝ) :
      F t x = G x * exp (-1 * (t + w * ∑ i, x i)^2) := by
    unfold F a G
    rw [← Real.exp_sum,← Real.exp_add,rankOne_square hb,Real.exp_add]
  have h := integral_integral_swap (f:=F) hi
  have h1 (t : ℝ) : (∫ x : Fin d → ℝ, F t x) = exp (-a*t^2) * √(Real.pi / b)^d := by
    unfold F
    rw [integral_const_mul,(gaussian_vector hb (w/b*t)).2]
  have h2 (x : Fin d → ℝ) : (∫ t, F t x) = G x * √Real.pi := by
    simp_rw [he]
    rw [integral_const_mul,(gaussian_translate zero_lt_one _).2,div_one]
  simp_rw [h1,h2] at h
  rw [integral_mul_const,integral_gaussian,integral_mul_const] at h
  exact (eq_div_iff (by positivity : √Real.pi ≠ 0)).mpr h.symm


variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem covariance_square (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (x : Fin d → ℝ) :
    x ⬝ᵥ (covMatrix d ν *ᵥ x) =
      (varLog ν + meanLog ν ^ 2) / d * (∑ j, x j ^ 2) -
      (meanLog ν / d)^2 * (∑ j, x j)^2 := by
  rw [dotProduct,sq (∑ j, x j),← mul_assoc,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [covariance_action hν]; ring

theorem covariance_integral (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hne : ν ≠ Measure.dirac (1/2)) (d : ℕ) [NeZero d] :
    (∫ x : Fin d → ℝ, exp (-(x ⬝ᵥ (covMatrix d ν *ᵥ x)))) =
      √Real.pi ^ d / √(covMatrix d ν).det := by
  have hv := varLog_pos hν hne
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  let b := (varLog ν + meanLog ν ^ 2) / d
  let w := meanLog ν / d
  let a := 1 - d*w^2/b
  have hb : 0 < b := by unfold b; positivity
  have he : a*b = varLog ν / d := by
    unfold a
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hb.ne']
    unfold b w
    field_simp
    ring
  have ha : 0 < a := pos_of_mul_pos_left (he.symm ▸ div_pos hv hd) hb.le
  have hd' : (covMatrix d ν).det = a * b^d := by
    rw [covariance_det hν,← he, mul_assoc, ← pow_succ',Nat.sub_add_cancel (NeZero.pos d)]
  simp_rw [covariance_square hν]
  have hsq : √(b ^ d) = √b ^ d := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),pow_right_comm (√b),Real.sq_sqrt hb.le]
  rw [rankOne_integral (d:=d) hb w ha, hd', Real.sqrt_mul ha.le,hsq,
    Real.sqrt_div Real.pi_pos.le,Real.sqrt_div Real.pi_pos.le,div_pow √Real.pi √b d]
  change √Real.pi / √a * (√Real.pi ^ d / √b ^ d) / √Real.pi =
    √Real.pi ^ d / (√a * √b ^ d)
  field_simp


end SpectralPhaseTransitionGeneralizedHermiteLaw
