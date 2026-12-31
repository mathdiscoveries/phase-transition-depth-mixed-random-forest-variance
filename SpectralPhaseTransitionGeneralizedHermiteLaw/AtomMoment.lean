/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CircleMinimum

/-!
# Poisson moments of the pure-atom model
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open Real (pi)
open scoped ComplexConjugate

/-- Density on an angular interval of length two pi. -/
noncomputable def atomDensity (θ : ℝ) := (2*pi)⁻¹ * (3 - 2 * √2 * Real.cos θ)⁻¹

theorem atomDensity_continuous : Continuous atomDensity :=
  continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => (atom_denom_pos θ).ne')

theorem poisson_power (n : ℕ) :
    (∫ θ, (atomDensity θ : ℂ) * circleMap 0 √2 θ ^ n ∂angleMeasure) = 1 := by
  have hr := poisson_mean (f:=fun z => z ^ n) (fun _ _ => by fun_prop)
  have hi := poisson_mean (f:=fun z => -Complex.I * z ^ n) (fun _ _ => by fun_prop)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hr hi
  have hc : Continuous fun θ => (atomDensity θ : ℂ) * circleMap 0 √2 θ ^ n :=
    by have := atomDensity_continuous; fun_prop
  have ht := hc.integrableOn_Icc (μ:=volume) (a:=-pi) (b:=pi) |>.mono_set Set.Ioc_subset_Icc_self
  simp only [one_pow,Complex.one_re,neg_mul,Complex.neg_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,zero_mul,one_mul,zero_sub,neg_neg,Complex.one_im] at hr hi
  unfold angleMeasure
  apply Complex.ext
  · refine (integral_re ht).symm.trans ?_
    change (∫ θ in Set.Ioc (-pi) pi, ((atomDensity θ : ℂ) * circleMap 0 √2 θ ^ n).re) = _
    simp only [atomDensity,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc,integral_const_mul]
    simpa only [mul_assoc,Complex.one_re] using hr
  · refine (integral_im ht).symm.trans ?_
    change (∫ θ in Set.Ioc (-pi) pi, ((atomDensity θ : ℂ) * circleMap 0 √2 θ ^ n).im) = _
    simp only [atomDensity,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,mul_assoc,integral_const_mul]
    simpa only [mul_assoc,Complex.one_im] using hi

/-- Pairing a monomial with a conjugated monomial on the circle. -/
noncomputable def atomMoment (m n : ℕ) (θ : ℝ) : ℂ :=
  (atomDensity θ : ℂ) * (circleMap 0 √2 θ ^ m * conj (circleMap 0 √2 θ ^ n))

theorem atomMoment_continuous (m n : ℕ) : Continuous (atomMoment m n) := by
  unfold atomMoment
  have := atomDensity_continuous
  fun_prop

theorem moment_high (m n : ℕ) (h : n ≤ m) :
    (∫ θ, atomMoment m n θ ∂angleMeasure) = 2 ^ n := by
  have he (θ : ℝ) : atomMoment m n θ =
      (2:ℂ)^n * ((atomDensity θ : ℂ) * circleMap 0 √2 θ ^ (m-n)) := by
    let z := circleMap 0 √2 θ
    have hz : z * conj z = 2 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
      simp [z,circleMap]
    have hx : z^m = z^(m-n) * z^n := by rw [← pow_add,Nat.sub_add_cancel h]
    change (atomDensity θ : ℂ) * (z^m * conj (z^n)) = _
    rw [hx,map_pow,← hz,mul_pow]
    unfold z
    ring
  simp_rw [he]
  rw [integral_const_mul,poisson_power,mul_one]

theorem moment_integral (m n : ℕ) :
    (∫ θ, atomMoment m n θ ∂angleMeasure) = 2 ^ min m n := by
  rcases le_total n m with h | h
  · rw [min_eq_right h,moment_high m n h]
  have he (θ) : atomMoment m n θ = conj (atomMoment n m θ) := by
    simp [atomMoment,mul_comm]
  simp_rw [he]
  rw [integral_conj,moment_high n m h,min_eq_left h]
  rw [map_pow,show (2:ℂ) = 1+1 by norm_num,map_add,map_one]

theorem shifted_moment (m n : ℕ) (x : ℝ) :
    (∫ θ, atomMoment m n (x+θ) ∂angleMeasure) = 2 ^ min m n := by
  have hp : Function.Periodic (atomMoment m n) (2*pi) := fun θ => by
    simp only [atomMoment,atomDensity,Real.cos_add_two_pi,periodic_circleMap 0 √2 θ]
  rw [← moment_integral,angleMeasure,← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -pi ≤ pi),← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -pi ≤ pi),intervalIntegral.integral_comp_add_left]
  convert hp.intervalIntegral_add_eq (x+ -pi) (-pi) using 2 <;> ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
