/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileIntegral

/-!
# Negligible scattering error for arbitrary fixed polynomial shifts
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

local notation "Strip" => Lp ℂ 2 stripMeasure
variable {r : ℕ} {v : ℝ → Strip} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem negligible_geometric {x : ℕ → ℂ} {K q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (r i j : ℕ) (h : ∀ D, ‖x D‖ ≤ K * (q^(D+i) + q^(D+j))) :
    Tendsto (fun D : ℕ => ((√D:ℝ):ℂ)^r * x D) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one r hq.1.le hq.2).mul_const
    (K*(q^i+q^j))
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun D => ?_) ht
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hd : √(D:ℝ) ≤ D := by
    rw [Real.sqrt_le_self_iff]
    cases D with
    | zero => simp
    | succ n => exact Or.inr (by exact_mod_cast Nat.succ_pos n)
  refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hd r) (h D)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add,pow_add]
  ring

theorem profile_polynomial_error (hv : Continuous v)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) {R q K : ℝ} (hR : 0 < R)
    (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (h : ∀ D E : ℕ, ‖((R⁻¹:ℝ):ℂ)^E * ((R⁻¹:ℝ):ℂ)^D *
          (hsInner (forestOp (r+1) ν D) (forestOp (r+1) ν E) : ℂ) -
        phaseIntegral r v D E‖ ≤ K * (q^D + q^E)) (P : ℝ[X]) :
    Tendsto (fun D : ℕ => (√D)^r *
      (forestVar (r+1) ν D P / (R^2)^D - profileIntegral r v R P D)) atTop (𝓝 0) := by
  let x := fun D E => (hsInner (forestOp (r+1) ν D) (forestOp (r+1) ν E) : ℂ)
  let y := fun (i j D : ℕ) => ((R⁻¹:ℝ):ℂ)^(D+j) * ((R⁻¹:ℝ):ℂ)^(D+i) *
    x (D+i) (D+j) - phaseIntegral r v (D+i) (D+j)
  let z := fun (i j : ℕ) => (P.coeff i : ℂ) * P.coeff j * ((R:ℂ)^i * R^j)
  have ht (i j) := (negligible_geometric (x:=y i j) hq r i j
    (fun D => h (D+i) (D+j))).const_mul (z i j)
  have hs : Tendsto (fun D : ℕ => ∑ i ∈ P.support, ∑ j ∈ P.support,
      z i j * (((√D:ℝ):ℂ)^r * y i j D)) atTop (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using
      tendsto_finsetSum P.support (fun i _ => tendsto_finsetSum P.support (fun j _ => ht i j))
  have hn : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have he (D : ℕ) : (( (√D)^r *
      (forestVar (r+1) ν D P / (R^2)^D - profileIntegral r v R P D) : ℝ) : ℂ) =
      ∑ i ∈ P.support, ∑ j ∈ P.support, z i j * (((√D:ℝ):ℂ)^r * y i j D) := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,profileIntegral_sum hv,
      Complex.ofReal_div,forest_gram hν]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_div,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [z,y,x,Complex.ofReal_inv,Complex.ofReal_pow,pow_add,inv_pow,← pow_mul,
      mul_comm 2 D]
    rw [pow_mul]
    field_simp
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hs
  simp only [Function.comp_def,← he,Complex.ofReal_re,Complex.zero_re] at hr
  exact hr

end SpectralPhaseTransitionGeneralizedHermiteLaw
