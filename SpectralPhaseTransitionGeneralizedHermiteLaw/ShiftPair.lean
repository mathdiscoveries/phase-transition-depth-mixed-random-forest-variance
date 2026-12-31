/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestGram
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProjectionWeight
public import SpectralPhaseTransitionGeneralizedHermiteLaw.GramParity

/-!
# Two different polynomial shifts of a projected overlap
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


open scoped ComplexConjugate

variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem kernel_pair_sum (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D : ℕ) (P Q : ℝ[X]) :
    inner ℝ (kernelMap d ν D P) (kernelMap d ν D Q) =
      ∑ i ∈ P.support, ∑ j ∈ Q.support, P.coeff i * (Q.coeff j *
        hsInner (forestOp d ν (D+i)) (forestOp d ν (D+j))) := by
  simp only [kernelMap,lsum_apply,sum_def,LinearMap.smulRight_apply,LinearMap.id_apply,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,forest_inner_eq hν]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem shift_pair_sum (P Q : ℝ[X]) (D : ℕ) (w R : ℝ) (z : ℂ) :
    (∑ i ∈ P.support, ∑ j ∈ Q.support, P.coeff i * (Q.coeff j *
      (R^i * R^j * (w * (conj z ^ (D+i) * z^(D+j)).re)))) =
      w * (conj (aeval ((R:ℂ)*z) P) * aeval ((R:ℂ)*z) Q).re * (‖z‖ ^ 2)^D := by
  have he : (∑ i ∈ P.support, ∑ j ∈ Q.support, (P.coeff i:ℂ) * ((Q.coeff j:ℂ) *
      ((R:ℂ)^i * R^j * (w * (conj z ^ (D+i) * z^(D+j)))))) =
      w * (conj (aeval ((R:ℂ)*z) P) * aeval ((R:ℂ)*z) Q) * ((‖z‖ ^ 2:ℝ):ℂ)^D := by
    rw [show ((‖z‖ ^ 2:ℝ):ℂ) = z * conj z by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]]
    simp only [aeval_def,eval₂_eq_sum,sum_def,map_sum,map_mul,map_pow,
      show ∀ x : ℝ, algebraMap ℝ ℂ x = (x:ℂ) from fun _ => rfl,Complex.conj_ofReal,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [pow_add,mul_pow]
    ring
  simpa only [Complex.re_sum,← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.re_mul_ofReal] using congrArg Complex.re he

theorem root_pair_eval (R : ℝ) (z : ℂ) (m i j : ℕ) (H P : ℝ[X])
    (hh : H = rootFactor R ^ m * P) :
    (conj (aeval ((R:ℂ)*z) (H * rootFactor R ^ i)) *
      aeval ((R:ℂ)*z) (H * rootFactor R ^ j)).re =
      ‖aeval ((R:ℂ)*z) P‖^2 * phaseProduct m i j ((R/(1-R)) • (z-1)) := by
  have hr : aeval ((R:ℂ)*z) (rootFactor R) = (R/(1-R)) • (z-1) := by
    simp only [rootFactor,map_mul,map_sub,aeval_C,aeval_X,
      show ∀ x : ℝ, algebraMap ℝ ℂ x = (x:ℂ) from fun _ => rfl,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  have hn (u : ℂ) : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * conj u := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [phaseProduct,← Complex.re_ofReal_mul,hn,hh]
  congr 1
  simp only [map_mul,map_pow,hr,pow_add]
  ring


end SpectralPhaseTransitionGeneralizedHermiteLaw
