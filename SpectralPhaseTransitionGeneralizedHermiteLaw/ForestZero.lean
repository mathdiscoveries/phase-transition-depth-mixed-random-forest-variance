/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Basic

/-!
# The forest operator at depth zero

`T_0` is the orthogonal projection onto the constant functions, and `‖T_0‖²_HS = 1`.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Polynomial
open scoped ENNReal NNReal

universe u

theorem isProbabilityMeasure_unit : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure]⟩

instance (d : ℕ) : IsProbabilityMeasure (cube d) := by
  have := isProbabilityMeasure_unit
  unfold cube; infer_instance

/-- The constant function `1` in `L²([0,1]^d)`. -/
noncomputable def oneVec (d : ℕ) : Lp ℝ 2 (cube d) := (memLp_const (1 : ℝ)).toLp fun _ => 1

theorem coeFn_oneVec (d : ℕ) : oneVec d =ᵐ[cube d] fun _ => 1 := MemLp.coeFn_toLp _

theorem norm_oneVec (d : ℕ) : ‖oneVec d‖ = 1 := by
  rw [oneVec, Lp.norm_toLp, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
  simp

theorem inner_oneVec (d : ℕ) (h : Lp ℝ 2 (cube d)) : inner ℝ (oneVec d) h = ∫ y, h y ∂cube d := by
  rw [L2.inner_def]
  refine integral_congr_ae ((coeFn_oneVec d).mono fun x hx => ?_)
  simp [hx]

theorem ae_mem_root {d : ℕ} (ω : List Bool → Fin d × ℝ) : ∀ᵐ x ∂cube d, x ∈ leaf ω [] := by
  have := isProbabilityMeasure_unit
  have h : ∀ j : Fin d, ∀ᵐ x ∂cube d, x j ∈ Set.Ioo (0 : ℝ) 1 := fun j =>
    (measurePreserving_eval (fun _ : Fin d => unitMeasure) j).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ae_all_iff.2 h] with x hx
  simpa [leaf, nodeBox] using fun j => hx j

theorem leafProj_zero {d : ℕ} (ω : List Bool → Fin d × ℝ) (h : Lp ℝ 2 (cube d)) :
    leafProj ω 0 h = inner ℝ (oneVec d) h • oneVec d := by
  have hone : oneVec d ∈ leafConstant ω 0 := fun w _ => ⟨1, (coeFn_oneVec d).mono fun x hx _ => hx⟩
  have hle : (Submodule.span ℝ (leafConstant ω 0)).topologicalClosure ≤
      Submodule.span ℝ {oneVec d} := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun f hf => ?_)
      (Submodule.closed_of_finiteDimensional _)
    obtain ⟨c, hc⟩ := hf [] rfl
    refine Submodule.mem_span_singleton.2 ⟨c, Lp.ext ?_⟩
    filter_upwards [hc, ae_mem_root ω, Lp.coeFn_smul c (oneVec d), coeFn_oneVec d] with x h1 h2 h3 h4
    rw [h3, Pi.smul_apply, h4, h1 h2, smul_eq_mul, mul_one]
  unfold leafProj
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := (Submodule.span ℝ (leafConstant ω 0)).topologicalClosure) ?_ fun w hw => ?_
  · exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span hone))
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hle hw)
    rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_oneVec,
      real_inner_comm h]
    simp

theorem forestOp_zero (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    forestOp d ν 0 = (innerSL ℝ (oneVec d)).smulRight (oneVec d) := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  refine clmOf_eq _ fun h => ?_
  simp only [leafProj_zero, integral_const, probReal_univ, one_smul]
  simp

theorem forestOp_zero_apply (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Lp ℝ 2 (cube d)) : forestOp d ν 0 h =ᵐ[cube d] fun _ => ∫ y, h y ∂cube d := by
  rw [forestOp_zero]
  change ((inner ℝ (oneVec d) h : ℝ) • oneVec d : Lp ℝ 2 (cube d)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (inner ℝ (oneVec d) h : ℝ) (oneVec d), coeFn_oneVec d] with x h1 h2
  rw [h1, Pi.smul_apply, h2, inner_oneVec, smul_eq_mul, mul_one]

theorem hsNormSq_rankOne {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E)
    (he : ‖e‖ = 1) : hsNormSq ((innerSL ℝ e).smulRight e) = 1 := by
  have hval : ∀ x : E, ‖(innerSL ℝ e).smulRight e x‖ₑ ^ 2 = ENNReal.ofReal (‖inner ℝ x e‖ ^ 2) :=
    fun x => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      congr 2
      change ‖(inner ℝ e x : ℝ) • e‖ = _
      rw [norm_smul, he, mul_one, real_inner_comm]
  refine le_antisymm (iSup₂_le fun s hs => ?_) ?_
  · simp_rw [hval]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    have h1 := hs.sum_inner_products_le (x := e) (s := Finset.univ)
    rw [he, one_pow] at h1
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h1)
    exact (Finset.sum_coe_sort s fun x => ‖inner ℝ x e‖ ^ 2).symm
  · have hs : Orthonormal ℝ (fun x : ({e} : Finset E) => (x : E)) := by
      refine ⟨fun x => ?_, fun x y hxy => ?_⟩
      · change ‖(x : E)‖ = 1
        rw [Finset.mem_singleton.1 x.2, he]
      · exact absurd (Subtype.ext ((Finset.mem_singleton.1 x.2).trans
          (Finset.mem_singleton.1 y.2).symm)) hxy
    refine le_trans ?_ (le_iSup₂ (f := fun (s : Finset E)
      (_ : Orthonormal ℝ (fun x : s => (x : E))) =>
        ∑ x ∈ s, ‖(innerSL ℝ e).smulRight e x‖ₑ ^ 2) {e} hs)
    rw [Finset.sum_singleton, hval, real_inner_self_eq_norm_sq, he]
    simp

theorem shiftComb_one (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ) :
    shiftComb d ν D 1 = forestOp d ν D := by
  simp [shiftComb]

theorem forestVar_zero_one (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    forestVar d ν 0 1 = 1 := by
  rw [forestVar, shiftComb_one, forestOp_zero, hsNormSq_rankOne _ (norm_oneVec d)]
  simp

theorem admissible_zero : admissible 0 = {1} := by
  ext q
  constructor
  · rintro ⟨h1, h2⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero h1] at h2 ⊢
    rw [eval_C] at h2
    rw [h2]; rfl
  · rintro rfl
    exact ⟨by simp, by simp⟩

theorem mixMin_zero (Q : ℝ[X] → ℝ) (H : ℝ[X]) : mixMin Q H 0 = Q H := by
  simp [mixMin, admissible_zero]

theorem isMixMinimizer_zero (Q : ℝ[X] → ℝ) (H : ℝ[X]) : IsMixMinimizer Q H 0 1 := by
  refine ⟨by simp [admissible_zero], fun p hp => ?_⟩
  rw [admissible_zero] at hp
  rw [Set.mem_singleton_iff.1 hp]

end SpectralPhaseTransitionGeneralizedHermiteLaw
