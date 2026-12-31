/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PathVolume

/-!
# An infinite sequence of positive and distinct moment rates
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Sum of the two child length moments of order `n+1`. -/
noncomputable def gapRate (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ∑ b : Bool, ∫ v, sideLength b v ^ (n+1) ∂ν

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem side_integrable (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (b : Bool) (n : ℕ) :
    Integrable (fun v => sideLength b v ^ (n+1)) ν := by
  apply Integrable.of_bound ((sideLength_measurable b).pow_const _).aestronglyMeasurable 1
  filter_upwards [hν] with v hv
  obtain ⟨hl,hr⟩ := sideLength_mem b hv
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ hl.le hr.le

theorem gapRate_pos (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) : 0 < gapRate ν n := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  exact fun b _ => positive_integral (side_integrable hν b n)
    (hν.mono fun _ hv => pow_pos (sideLength_mem b hv).1 _)

theorem gapRate_strict (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) : StrictAnti (gapRate ν) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  unfold gapRate
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro b _
  apply sub_pos.mp
  rw [← integral_sub (side_integrable hν b n) (side_integrable hν b (n+1))]
  apply positive_integral ((side_integrable hν b n).sub (side_integrable hν b (n+1)))
  filter_upwards [hν] with v hv
  obtain ⟨hl,hr⟩ := sideLength_mem b hv
  rw [Pi.sub_apply,pow_succ _ (n+1)]
  exact sub_pos.mpr (mul_lt_of_lt_one_right (by positivity) hr)

theorem volume_moments (d : ℕ) [NeZero d] (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (D n : ℕ) :
    (∫ ω, ∑ w : Fin D → Bool, boxVol ω (List.ofFn w)^(n+1) ∂treeLaw d ν) = gapRate ν n ^ D := by
  rw [integral_finsetSum _ fun w _ => boxVol_integrable hν w n]
  simp_rw [path_moment]
  rw [← Fintype.prod_sum (κ := fun _ : Fin D => Bool)
    (fun _ b => ∫ v, sideLength b v ^ (n+1) ∂ν)]
  simp [gapRate]

theorem forest_moment (d : ℕ) [NeZero d] (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (D n : ℕ) :
    (∫ p, forestKernel d ν D p.1 p.2 * gapTest n p ∂(cube d).prod (cube d)) =
      gapRate ν n ^ D * unitGap n ^ d := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  have hc := (validTree_ae (d := d) hν).mono fun _ hw => treeKernel_energy hw D
  have hj := joint_memLp (measurable_treeKernel D) (treeKernel_memLp D) hc
  have hi := hj.integrable_mul ((gapTest_memLp (d := d) n).comp_snd (treeLaw d ν))
  simp_rw [forestKernel, ← integral_mul_const]
  rw [← integral_integral_swap (f := fun ω p => treeKernel D ω p * gapTest n p) hi,
    ← volume_moments d hν, ← integral_mul_const]
  exact integral_congr_ae ((validTree_ae hν).mono fun ω hw => tree_moment hw D n)

theorem comb_moment (d : ℕ) [NeZero d] (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (D n : ℕ) (P : ℝ[X]) :
    (∫ p, combKernel d ν D P p.1 p.2 * gapTest n p ∂(cube d).prod (cube d)) =
      P.eval (gapRate ν n) * gapRate ν n ^ D * unitGap n ^ d := by
  simp_rw [combKernel, Finset.sum_mul]
  rw [integral_finsetSum, eval_eq_sum_range]
  · simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc (P.coeff j), integral_const_mul, forest_moment d hν, pow_add]
    ring
  exact fun j _ => ((forest_kernel (d := d) hν (D+j)).1.const_mul (P.coeff j)).integrable_mul
    (gapTest_memLp n)

end SpectralPhaseTransitionGeneralizedHermiteLaw
