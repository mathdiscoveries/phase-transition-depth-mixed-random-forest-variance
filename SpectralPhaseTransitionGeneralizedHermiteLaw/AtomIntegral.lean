/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PhasePower
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestGram

/-!
# Polynomial combinations in the pure-atom angular representation
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate

variable {r : ℕ}

theorem atom_summation (P : ℝ[X]) (D : ℕ) (w z : ℂ) :
    (∑ i ∈ P.support, ∑ j ∈ P.support,
      (P.coeff i : ℂ) * ((P.coeff j : ℂ) * (w * conj z ^ (D+j) * z^(D+i)))) =
      w * (‖aeval z P‖ ^ 2 : ℝ) * (‖z‖ ^ 2 : ℝ) ^ D := by
  have h (u : ℂ) : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * conj u := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [h,h,aeval_def,eval₂_eq_sum,sum_def]
  simp only [map_sum,map_mul,map_pow,show ∀ x : ℝ, algebraMap ℝ ℂ x = (x:ℂ) from fun _ => rfl,Complex.conj_ofReal,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add,pow_add,mul_pow]
  ring

/-- Exact integral for all polynomial shifts in dimension r+1, before the depth scaling. -/
theorem atom_integral {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (P : ℝ[X]) (D : ℕ) :
    forestVar (r+1) (Measure.dirac a) D P =
      ∫ p, (∏ i, atomDensity (angles p i)) * ‖aeval (atomPoint p) P‖ ^ 2 *
        (‖atomPoint p‖ ^ 2) ^ D ∂torusMeasure r := by
  have h := (ae_dirac_iff measurableSet_Ioo).mpr ha
  let F := fun (i j : ℕ) (p : ℝ × (Fin r → ℝ)) =>
    (P.coeff i : ℂ) * ((P.coeff j : ℂ) * (jointMoment 0 0 p *
      conj (atomPoint p) ^ (D+j) * atomPoint p ^ (D+i)))
  have hi (i j) : Integrable (F i j) (torusMeasure r) := torus_integrable
    (continuous_const.mul (continuous_const.mul (((jointMoment_continuous 0 0).mul
      ((Complex.continuous_conj.comp atomPoint_continuous).pow (D+j))).mul
        (atomPoint_continuous.pow (D+i)))))
  apply Complex.ofReal_injective
  rw [forest_gram h]
  rw [← integral_complex_ofReal]
  calc
    _ = ∑ i ∈ P.support, ∑ j ∈ P.support, ∫ p, F i j p ∂torusMeasure r := by
      simp only [Complex.ofReal_sum,Complex.ofReal_mul,moment_power ha,F,integral_const_mul]
    _ = ∫ p, ∑ i ∈ P.support, ∑ j ∈ P.support, F i j p ∂torusMeasure r := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      dsimp only [F]
      rw [atom_summation]
      simp [jointMoment,atomMoment,Complex.ofReal_prod]

end SpectralPhaseTransitionGeneralizedHermiteLaw
