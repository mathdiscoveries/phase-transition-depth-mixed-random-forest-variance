/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.GapRates

/-!
# Linear independence of the shifted forest kernels at every depth
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Linear realization of a depth polynomial in the Hilbert space of kernels. -/
noncomputable def kernelMap (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (D : ℕ) : ℝ[X] →ₗ[ℝ] Lp ℝ 2 ((cube d).prod (cube d)) :=
  Polynomial.lsum fun j => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
    (classOf ((cube d).prod (cube d)) (fun p => forestKernel d ν (D+j) p.1 p.2))

theorem kernelMap_ae (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D : ℕ) (P : ℝ[X]) :
    kernelMap d ν D P =ᵐ[(cube d).prod (cube d)] fun p => combKernel d ν D P p.1 p.2 := by
  rw [kernelMap, lsum_apply, sum_over_range _ (fun _ => map_zero _)]
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  let f := fun j => classOf ((cube d).prod (cube d)) (fun p => forestKernel d ν (D+j) p.1 p.2)
  have he (j : ℕ) : ∀ᵐ p ∂(cube d).prod (cube d), (P.coeff j • f j : Lp ℝ 2 _) p =
      P.coeff j * forestKernel d ν (D+j) p.1 p.2 := by
    filter_upwards [Lp.coeFn_smul (P.coeff j) (f j),
      coeFn_classOf (forest_kernel (d := d) hν (D+j)).1] with p hp he
    rw [hp,Pi.smul_apply,smul_eq_mul]
    exact congrArg (P.coeff j * ·) he
  filter_upwards [ae_all_iff.mpr he] with p hp
  rw [Finset.sum_apply,combKernel]
  exact Finset.sum_congr rfl fun j _ => hp j

theorem forestVar_eq_sq (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D : ℕ) (P : ℝ[X]) :
    forestVar d ν D P = ‖kernelMap d ν D P‖ ^ 2 := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨hm,he⟩ := comb_kernel (d := d) hν D P
  have hk : kernelMap d ν D P = classOf ((cube d).prod (cube d))
      (fun p => combKernel d ν D P p.1 p.2) :=
    Lp.ext ((kernelMap_ae hν D P).trans (coeFn_classOf hm).symm)
  rw [forestVar, hsNormSq_kernel (K := combKernel d ν D P) hm he,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), hk, row_norm_sq hm]

/-- Lemma 4.1 via positive real moments instead of Fourier frequencies. -/
theorem kernelMap_injective (d : ℕ) [NeZero d] (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (D : ℕ) : Function.Injective (kernelMap d ν D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P h
  have hz : ∀ᵐ p ∂(cube d).prod (cube d), combKernel d ν D P p.1 p.2 = 0 := by
    have ht := kernelMap_ae (d := d) hν D P
    rw [h] at ht
    exact ht.symm.trans (Lp.coeFn_zero ℝ 2 _)
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun i : Fin (P.natDegree+1) => gapRate ν i.val)
    ((gapRate_strict hν).injective.comp Fin.val_injective) _ (by simp)
  intro i
  have ht := comb_moment d hν D i.val P
  have h0 : (∫ p, combKernel d ν D P p.1 p.2 * gapTest i.val p ∂(cube d).prod (cube d)) = 0 :=
    integral_eq_zero_of_ae (hz.mono fun p hp => by simp [hp])
  rw [h0] at ht
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right
    (pow_ne_zero d (unitGap_pos _).ne'))).resolve_right (pow_ne_zero D (gapRate_pos hν _).ne')

theorem forestVar_pos (d : ℕ) [NeZero d] (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (D : ℕ) {P : ℝ[X]} (hp : P ≠ 0) : 0 < forestVar d ν D P := by
  rw [forestVar_eq_sq hν]
  exact pow_pos (norm_pos_iff.mpr (fun h => hp (kernelMap_injective d hν D
    (h.trans (map_zero _).symm)))) _

end SpectralPhaseTransitionGeneralizedHermiteLaw
