/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.KernelBasis

/-!
# The Hilbert–Schmidt norm of a real square-integrable kernel
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Extend each finite orthonormal system before applying Parseval, so the supremum
definition works even on spaces with no preferred basis. -/
theorem hsNormSq_of_basis_sums {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (c : ℝ≥0∞)
    (hc : ∀ (w : Set E) (b : HilbertBasis w ℝ E), ⇑b = ((↑) : w → E) →
      ∑' i, ‖T (b i)‖ₑ ^ 2 = c) : hsNormSq T = c := by
  classical
  refine le_antisymm (iSup₂_le fun s hs => ?_) ?_
  · obtain ⟨w,b,hsw,hb⟩ := hs.exists_hilbertBasis_extension
    let j : s → w := fun e => ⟨e.val, hsw e.property⟩
    have hj : Function.Injective j := fun _ _ he => Subtype.ext (congrArg (fun x : w => x.val) he)
    rw [← hc w b hb, hb, ENNReal.tsum_eq_iSup_sum]
    refine le_iSup_of_le (Finset.univ.image j) ?_
    rw [Finset.sum_image hj.injOn]
    exact (Finset.sum_coe_sort s fun e => ‖T e‖ₑ ^ 2).symm.le
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℝ E
  have ho := b.orthonormal
  rw [← hc w b hb, hb, ENNReal.tsum_eq_iSup_sum]
  rw [hb] at ho
  apply iSup_le
  intro s
  let t := s.image ((↑) : w → E)
  have ht : ∀ x : t, (x : E) ∈ w := by
    intro x
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp x.property
    exact hy ▸ y.property
  let j : t → w := fun e => ⟨e.val, ht e⟩
  have hj : Function.Injective j := fun _ _ he => Subtype.ext (congrArg (fun x : w => x.val) he)
  have hot : Orthonormal ℝ ((↑) : t → E) := ho.comp j hj
  unfold hsNormSq
  refine le_iSup₂_of_le t hot ?_
  unfold t
  rw [Finset.sum_image Subtype.val_injective.injOn]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [SecondCountableTopology (Lp ℝ 2 μ)] {K : X → X → ℝ} {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

theorem hsNormSq_kernel (hK : MemLp (fun p : X × X => K p.1 p.2) 2 (μ.prod μ))
    (hT : ∀ h, T h =ᵐ[μ] fun x => ∫ y, K x y * h y ∂μ) :
    hsNormSq T = ENNReal.ofReal (∫ p, K p.1 p.2 ^ 2 ∂μ.prod μ) := by
  apply hsNormSq_of_basis_sums
  intro w b hb
  have ho := b.orthonormal
  rw [hb] at ho
  have : Countable w := (countable_orthonormal ho).to_subtype
  rw [kernel_basis_sum hK hT b, ofReal_integral_eq_lintegral_ofReal hK.integrable_sq
    (Eventually.of_forall fun p => sq_nonneg _)]
  apply lintegral_congr
  intro p
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem variance_kernel.{u} (hK : MemLp (fun p : X × X => K p.1 p.2) 2 (μ.prod μ))
    (hT : ∀ h, T h =ᵐ[μ] fun x => ∫ y, K x y * h y ∂μ)
    {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {W : Lp ℝ 2 μ → Ω → ℝ} (hW : IsWhiteNoise Pr W) (f : Lp ℝ 2 μ)
    (n σ : ℝ) (hn : 0 < n) :
    ∫ x, variance (fun ω => inner ℝ f (classOf μ (K x)) +
      σ / √n * W (classOf μ (K x)) ω) Pr ∂μ =
      σ ^ 2 / n * (hsNormSq T).toReal := by
  rw [integrated_noise hK hW f n σ hn, hsNormSq_kernel hK hT,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

end SpectralPhaseTransitionGeneralizedHermiteLaw
