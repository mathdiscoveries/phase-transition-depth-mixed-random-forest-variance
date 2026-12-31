/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Compactness.Lindelof
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Variance

/-!
# Parseval for rows of a square-integrable kernel
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem lintegral_real_sq {X : Type} [MeasurableSpace X] {μ : Measure X} (h : Lp ℝ 2 μ) :
    ∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ = ‖h‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.memLp h).aestronglyMeasurable]
  have he : ∀ y : ℝ≥0∞, (y ^ (1 / (2 : ℝ))) ^ 2 = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simp [-one_div, he]

/-- A coordinate functional separates each basis vector from all the others. -/
theorem countable_orthonormal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] {s : Set E} (hs : Orthonormal ℝ ((↑) : s → E)) :
    s.Countable := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  refine ⟨{y | inner ℝ x y ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, ?_⟩
  ext y
  rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, hy⟩
    by_contra h
    exact hne (hs.2 (show (⟨x,hx⟩ : s) ≠ ⟨y,hy⟩ from fun e => h (congrArg Subtype.val e).symm))
  · intro he; subst y
    refine ⟨?_, hx⟩
    rw [real_inner_self_eq_norm_sq, show ‖x‖ = 1 from hs.1 ⟨x,hx⟩]
    norm_num

theorem basis_energy {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (x : E) :
    ∑' i, ‖inner ℝ x (b i)‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have he (i) : inner ℝ x (b i) * inner ℝ (b i) x = ‖inner ℝ x (b i)‖ ^ 2 := by
    rw [real_inner_comm (b i), Real.norm_eq_abs, sq_abs, sq]
  have h := b.hasSum_inner_mul_inner x x
  simp_rw [he, real_inner_self_eq_norm_sq] at h
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable, h.tsum_eq]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {K : X → X → ℝ} {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

theorem kernel_row_rep (hK : MemLp (fun p : X × X => K p.1 p.2) 2 (μ.prod μ))
    (hT : ∀ h, T h =ᵐ[μ] fun x => ∫ y, K x y * h y ∂μ) (h : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, T h x = inner ℝ (classOf μ (K x)) h := by
  filter_upwards [hT h, kernel_rows hK] with x hx hrow
  exact hx.trans (row_inner hrow h).symm

theorem kernel_basis_sum (hK : MemLp (fun p : X × X => K p.1 p.2) 2 (μ.prod μ))
    (hT : ∀ h, T h =ᵐ[μ] fun x => ∫ y, K x y * h y ∂μ)
    {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 = ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂μ.prod μ := by
  simp_rw [← lintegral_real_sq (T (b _))]
  rw [← lintegral_tsum (fun i => ((Lp.stronglyMeasurable (T (b i))).measurable.enorm.pow_const 2).aemeasurable),
    lintegral_prod _ (hK.aestronglyMeasurable.aemeasurable.enorm.pow_const 2)]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => kernel_row_rep hK hT (b i), kernel_rows hK] with x hx hg
  simp_rw [hx, basis_energy]
  rw [← lintegral_real_sq]
  exact lintegral_congr_ae ((coeFn_classOf hg).mono fun y hy => congrArg (fun z : ℝ => ‖z‖ₑ^2) hy)

end SpectralPhaseTransitionGeneralizedHermiteLaw
