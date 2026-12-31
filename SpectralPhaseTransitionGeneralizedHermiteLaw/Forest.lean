/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.TreeKernel
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Averaging
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Threshold

/-!
# Expected projections and signed shifts of arbitrary finite depth
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- For each pair of points, average the tree kernel over the full product law. -/
noncomputable def forestKernel (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ)
    (x y : Fin d → ℝ) : ℝ := ∫ ω, treeKernel D ω (x,y) ∂treeLaw d ν

/-- Kernel corresponding to the whole polynomial in the forward depth shift. -/
noncomputable def combKernel (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ)
    (P : ℝ[X]) (x y : Fin d → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * forestKernel d ν (D+j) x y

section
variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem forest_kernel (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (D : ℕ) :
    MemLp (fun p => forestKernel d ν D p.1 p.2) 2 ((cube d).prod (cube d)) ∧
    (∀ h, forestOp d ν D h =ᵐ[cube d] fun x => ∫ y, forestKernel d ν D x y * h y ∂cube d) ∧
    hsNormSq (forestOp d ν D) ≤ 2^D := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  have hc := (validTree_ae (d := d) hν).mono fun _ hw => treeKernel_energy hw D
  have hj := joint_memLp (measurable_treeKernel D) (treeKernel_memLp D) hc
  obtain ⟨hm,he⟩ := mean_memLp hj hc
  have hrep (h : Lp ℝ 2 (cube d)) :
      forestOp d ν D h =ᵐ[cube d] fun x => ∫ y, forestKernel d ν D x y * h y ∂cube d := by
    rw [forest_expectation hν]
    exact mean_kernel_rep hj hm h (integrable_leafProj hν D h)
      ((validTree_ae hν).mono fun _ hw => leafProj_kernel hw D h)
  refine ⟨hm,hrep,?_⟩
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  rw [hsNormSq_kernel (K := forestKernel d ν D) hm hrep]
  exact (ENNReal.ofReal_le_ofReal he).trans (by simp)

theorem comb_kernel (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1) (D : ℕ) (P : ℝ[X]) :
    MemLp (fun p => combKernel d ν D P p.1 p.2) 2 ((cube d).prod (cube d)) ∧
    ∀ h, shiftComb d ν D P h =ᵐ[cube d] fun x => ∫ y, combKernel d ν D P x y * h y ∂cube d := by
  have hm (j : ℕ) := (forest_kernel (d := d) hν (D+j)).1
  constructor
  · exact memLp_finsetSum _ fun j _ => (hm j).const_mul (P.coeff j)
  intro h
  have he (j : ℕ) : ∀ᵐ x ∂cube d,
      (P.coeff j • forestOp d ν (D+j) h : Lp ℝ 2 (cube d)) x =
        ∫ y, P.coeff j * forestKernel d ν (D+j) x y * h y ∂cube d := by
    filter_upwards [Lp.coeFn_smul (P.coeff j) (forestOp d ν (D+j) h),
      (forest_kernel hν (D+j)).2.1 h] with x hx hx'
    rw [hx, Pi.smul_apply, smul_eq_mul, hx']
    simp_rw [mul_assoc, integral_const_mul]
  have hi (j : ℕ) : ∀ᵐ x ∂cube d, Integrable
      (fun y => P.coeff j * forestKernel d ν (D+j) x y * h y) (cube d) := by
    filter_upwards [kernel_rows (K := forestKernel d ν (D+j)) (hm j)] with x hx
    exact (hx.const_mul _).integrable_mul (Lp.memLp h)
  rw [shiftComb, sum_apply]
  simp_rw [smul_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr he, ae_all_iff.mpr hi] with x hx hx'
  rw [Finset.sum_apply]
  simp_rw [hx, combKernel, Finset.sum_mul]
  exact (integral_finsetSum _ (fun j _ => hx' j)).symm
end

/-- Forest expectation and the Hilbert–Schmidt bounds in every positive dimension. -/
theorem forest_operator_setup (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) :
    (∀ (D : ℕ) (h : Lp ℝ 2 (cube d)),
      Integrable (fun ω => leafProj ω D h) (treeLaw d ν) ∧
        forestOp d ν D h = ∫ ω, leafProj ω D h ∂treeLaw d ν) ∧
    (∀ h : Lp ℝ 2 (cube d), forestOp d ν 0 h =ᵐ[cube d] fun _ => ∫ y, h y ∂cube d) ∧
    (∀ D : ℕ, hsNormSq (forestOp d ν D) ≤ 2 ^ D) ∧
    ∀ (D : ℕ) (P : ℝ[X]), hsNormSq (shiftComb d ν D P) < ∞ := by
  have h := ae_unit_of_prob hν
  refine ⟨fun D g => ⟨integrable_leafProj h D g, forest_expectation h D g⟩,
    forestOp_zero_apply d ν, fun D => (forest_kernel h D).2.2, ?_⟩
  intro D P
  obtain ⟨hm,he⟩ := comb_kernel (d := d) h D P
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  rw [hsNormSq_kernel (K := combKernel d ν D P) hm he]
  exact ENNReal.ofReal_lt_top

/-- The integrated variance for a shared Gaussian white noise observation. The deterministic
signal and the same noise process are tested against every row of the combined kernel. -/
theorem white_noise_variance.{u} (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (D : ℕ) (P : ℝ[X]) :
    ∃ K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ,
      MemLp (fun p : (Fin d → ℝ) × (Fin d → ℝ) => K p.1 p.2) 2 ((cube d).prod (cube d)) ∧
      (∀ h : Lp ℝ 2 (cube d), shiftComb d ν D P h =ᵐ[cube d] fun x => ∫ y, K x y * h y ∂cube d) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (W : Lp ℝ 2 (cube d) → Ω → ℝ), IsWhiteNoise Pr W →
        ∀ (fTrue : Lp ℝ 2 (cube d)) (n σ : ℝ), 0 < n → 0 ≤ σ →
          ∫ x, variance (fun ω => inner ℝ fTrue (classOf (cube d) (K x)) +
              σ / √n * W (classOf (cube d) (K x)) ω) Pr ∂cube d =
            σ ^ 2 / n * forestVar d ν D P := by
  obtain ⟨hm,he⟩ := comb_kernel (d := d) (ae_unit_of_prob hν) D P
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  refine ⟨combKernel d ν D P,hm,he,?_⟩
  intro Ω _ Pr _ W hW f n σ hn _
  exact variance_kernel (K := combKernel d ν D P) hm he hW f n σ hn

end SpectralPhaseTransitionGeneralizedHermiteLaw
