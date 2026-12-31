/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Polarization
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PolynomialKernel

/-!
# The finite depth form written as a Gram matrix
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem forest_inner_eq (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D E : ℕ) :
    inner ℝ (classOf ((cube d).prod (cube d)) (fun p => forestKernel d ν D p.1 p.2))
      (classOf ((cube d).prod (cube d)) (fun p => forestKernel d ν E p.1 p.2)) =
      hsInner (forestOp d ν D) (forestOp d ν E) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨hm,he,_⟩ := forest_kernel (d:=d) hν D
  obtain ⟨hn,hf,_⟩ := forest_kernel (d:=d) hν E
  rw [hsInner_kernel (K:=forestKernel d ν D) (L:=forestKernel d ν E) hm he hn hf,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_classOf hm,coeFn_classOf hn] with p hp hq
  simp [hp,hq,mul_comm]

theorem forest_gram (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D : ℕ) (P : ℝ[X]) :
    forestVar d ν D P = ∑ i ∈ P.support, ∑ j ∈ P.support, P.coeff i * (P.coeff j *
      hsInner (forestOp d ν (D+i)) (forestOp d ν (D+j))) := by
  rw [forestVar_eq_sq hν,← real_inner_self_eq_norm_sq,kernelMap,lsum_apply,sum_def]
  simp only [LinearMap.smulRight_apply,LinearMap.id_apply,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,forest_inner_eq hν]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end SpectralPhaseTransitionGeneralizedHermiteLaw
