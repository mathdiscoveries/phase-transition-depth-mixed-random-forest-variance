/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfilePair
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PhasePower
public import SpectralPhaseTransitionGeneralizedHermiteLaw.MeanError

/-!
# Products of profile moments in common and relative phases
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate
local notation "Strip" => Lp ℂ 2 stripMeasure
local notation "π" => Real.pi
variable {r : ℕ} {v : ℝ → Strip}

theorem shifted_profile (hv : Function.Periodic v (2*π)) (m n : ℕ) (x : ℝ) :
    (∫ θ, profileMoment v m n (x+θ) ∂angleMeasure) =
      ∫ θ, profileMoment v m n θ ∂angleMeasure := by
  have hp : Function.Periodic (profileMoment v m n) (2*π) := fun θ => by
    simp only [profileMoment,profileWeight,hv θ,wave_period m θ,wave_period n θ]
  rw [angleMeasure,← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π),← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π),intervalIntegral.integral_comp_add_left]
  convert hp.intervalIntegral_add_eq (x+ -π) (-π) using 2 <;> ring

/-- Joint Fourier integrand for the product profile. -/
noncomputable def jointProfile (v : ℝ → Strip) (k l : Fin (r+1) → ℕ)
    (p : ℝ × (Fin r → ℝ)) : ℂ :=
  ∏ i, profileMoment v (k i) (l i) (angles p i)

theorem jointProfile_continuous (hv : Continuous v) (k l : Fin (r+1) → ℕ) :
    Continuous (jointProfile v k l) :=
  continuous_finsetProd _ fun i _ => (profileMoment_continuous hv _ _).comp (angles_continuous i)

theorem jointProfile_integral (hv : Continuous v) (hp : Function.Periodic v (2*π))
    (k l : Fin (r+1) → ℕ) :
    ∫ p, jointProfile v k l p ∂torusMeasure r =
      ∏ i, ∫ θ, profileMoment v (k i) (l i) θ ∂angleMeasure := by
  have hi := torus_integrable (jointProfile_continuous hv k l)
  rw [torus_prod] at hi ⊢
  have : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  rw [integral_prod _ hi,Fin.prod_univ_succ]
  have he (x : ℝ) : (∫ y, jointProfile v k l (x,y) ∂Measure.pi (fun _ : Fin r => angleMeasure)) =
      profileMoment v (k 0) (l 0) x *
        ∏ i : Fin r, ∫ θ, profileMoment v (k i.succ) (l i.succ) θ ∂angleMeasure := by
    simp only [jointProfile,Fin.prod_univ_succ,angles,Fin.cons_zero,Fin.cons_succ]
    rw [integral_const_mul,integral_fin_nat_prod_eq_prod
      (fun i : Fin r => fun y => profileMoment v (k i.succ) (l i.succ) (x+y))]
    simp_rw [shifted_profile hp]
  simp_rw [he]
  rw [integral_mul_const]

theorem product_error {d : ℕ} {x y : Fin d → ℂ} {u : Fin d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 2)
    (h : ∀ i, ‖x i‖ ≤ B ∧ ‖x i - y i‖ ≤ B*u i) (s : Finset (Fin d)) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ (3*B)^s.card * ∑ i ∈ s, u i := by
  have hy (i) : ‖y i‖ ≤ 3*B := by
    have he := norm_sub_norm_le (y i) (x i)
    rw [norm_sub_rev] at he
    nlinarith [(h i).1,(h i).2,(hu i).2]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi,pow_succ',mul_add]
    rw [← sub_add_sub_cancel _ (x i * ∏ j ∈ s, y j),← mul_sub,← sub_mul,add_comm (_ * u i)]
    have hp : ‖∏ j ∈ s, y j‖ ≤ (3*B)^s.card := by
      rw [norm_prod]
      simpa using Finset.prod_le_prod₀ (fun j (_ : j ∈ s) => norm_nonneg (y j)) (fun j _ => hy j)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,mul_assoc (3*B) _ (∑ j ∈ s, u j),mul_right_comm (3*B) _ (u i)]
    exact add_le_add (mul_le_mul ((h i).1.trans (by linarith)) ih (norm_nonneg _) (by positivity))
      (mul_le_mul ((h i).2.trans (mul_le_mul_of_nonneg_right (by linarith) (hu i).1))
        hp (norm_nonneg _) (mul_nonneg (by positivity) (hu i).1))



/-- Mean of the unit phases. -/
noncomputable def phaseMean (p : ℝ × (Fin r → ℝ)) : ℂ :=
  (∑ i, wave 1 (angles p i)) / ((r+1:ℕ):ℂ)

theorem phaseMean_continuous : Continuous (phaseMean (r:=r)) :=
  (continuous_finsetSum _ fun i _ => (wave_continuous 1).comp (angles_continuous i)).div_const _

theorem jointProfile_factor (k l : Fin (r+1) → ℕ) (p : ℝ × (Fin r → ℝ)) :
    jointProfile v k l p = (∏ i, (profileWeight v (angles p i) : ℂ)) *
      (∏ i, wave 1 (angles p i) ^ k i) * (∏ i, conj (wave 1 (angles p i)) ^ l i) := by
  simp only [jointProfile,profileMoment,Finset.prod_mul_distrib,wave_pow,pow_one,map_pow]

theorem jointProfile_left (k l : Fin (r+1) → ℕ) (i : Fin (r+1)) (p : ℝ × (Fin r → ℝ)) :
    jointProfile v (bump k i) l p = jointProfile v k l p * wave 1 (angles p i) := by
  rw [jointProfile_factor,jointProfile_factor,prod_bump (fun j => wave 1 (angles p j))]
  ring

theorem jointProfile_right (k l : Fin (r+1) → ℕ) (i : Fin (r+1)) (p : ℝ × (Fin r → ℝ)) :
    jointProfile v k (bump l i) p = jointProfile v k l p * conj (wave 1 (angles p i)) := by
  rw [jointProfile_factor,jointProfile_factor,prod_bump (fun j => conj (wave 1 (angles p j)))]
  ring

theorem jointProfile_error {ν : Measure ℝ} {ε t B : ℝ}
    (hv : Continuous v) (hp : Function.Periodic v (2*π))
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (h : ∀ m n, ‖scaledPair ν ε m n‖ ≤ B ∧
      ‖scaledPair ν ε m n - ∫ θ, profileMoment v m n θ ∂angleMeasure‖ ≤ B * (t^m + t^n))
    (k l : Fin (r+1) → ℕ) :
    ‖(∏ i, scaledPair ν ε (k i) (l i)) - ∫ p, jointProfile v k l p ∂torusMeasure r‖ ≤
      (3*B)^(r+1) * (loss t k + loss t l) := by
  rw [jointProfile_integral hv hp,loss,loss,← Finset.sum_add_distrib]
  have hu (i) : t^(k i)+t^(l i) ∈ Set.Icc (0:ℝ) 2 := by
    have ht' := ht.1
    refine ⟨by positivity, ?_⟩
    linarith [pow_le_one₀ ht'.le ht.2.le (n:=k i), pow_le_one₀ ht'.le ht.2.le (n:=l i)]
  simpa only [Finset.card_univ,Fintype.card_fin] using
    product_error hB hu (fun i => h (k i) (l i)) Finset.univ


end SpectralPhaseTransitionGeneralizedHermiteLaw
