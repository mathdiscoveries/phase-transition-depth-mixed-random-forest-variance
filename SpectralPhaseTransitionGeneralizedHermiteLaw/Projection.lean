/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Leaves
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Basic

/-!
# The leaf projection as a finite sum of cell averages
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d D : ℕ} {ω : List Bool → Fin d × ℝ}

/-- Cell indicator in the real cube Hilbert space. -/
noncomputable def cellVec (ω : List Bool → Fin d × ℝ) (w : List Bool) : Lp ℝ 2 (cube d) :=
  classOf (cube d) ((leaf ω w).indicator (fun _ => 1))

theorem cellVec_ae (ω : List Bool → Fin d × ℝ) (w : List Bool) :
    cellVec ω w =ᵐ[cube d] (leaf ω w).indicator (fun _ => 1) :=
  coeFn_classOf ((memLp_const _).indicator (measurable_leaf ω w).nullMeasurableSet)

theorem cell_inner (ω : List Bool → Fin d × ℝ) (w : List Bool) (h : Lp ℝ 2 (cube d)) :
    inner ℝ h (cellVec ω w) = ∫ x in leaf ω w, h x ∂cube d := by
  rw [L2.inner_def, ← integral_indicator (measurable_leaf ω w)]
  apply integral_congr_ae
  filter_upwards [cellVec_ae ω w] with x hx
  by_cases e : x ∈ leaf ω w <;> simp [hx,e]

/-- The finite expansion, with arbitrary real values assigned to the cells. -/
noncomputable def stepVec (ω : List Bool → Fin d × ℝ) (D : ℕ) (a : List Bool → ℝ) :
    Lp ℝ 2 (cube d) := ∑ i : Fin D → Bool, a (List.ofFn i) • cellVec ω (List.ofFn i)

theorem stepVec_ae (hω : validTree ω) (D : ℕ) (a : List Bool → ℝ) :
    ∀ᵐ x ∂cube d, ∀ w : List Bool, w.length = D → x ∈ leaf ω w → stepVec ω D a x = a w := by
  have hm : ∀ᵐ x ∂cube d, ∀ w, (a w • cellVec ω w : Lp ℝ 2 (cube d)) x =
      a w * (leaf ω w).indicator (fun _ => (1:ℝ)) x := by
    apply ae_all_iff.mpr
    intro w
    filter_upwards [Lp.coeFn_smul (a w) (cellVec ω w), cellVec_ae ω w] with x hx he
    rw [hx, Pi.smul_apply, he, smul_eq_mul]
  have hv : stepVec ω D a =ᵐ[cube d] fun x =>
      ∑ i : Fin D → Bool, (a (List.ofFn i) • cellVec ω (List.ofFn i) : Lp ℝ 2 (cube d)) x :=
    by
      unfold stepVec
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      filter_upwards with x
      rw [Finset.sum_apply]
  filter_upwards [hm,hv] with x hx he
  intro w hw h
  obtain ⟨i,rfl⟩ := leaf_index hw
  rw [he, Finset.sum_eq_single i, hx, Set.indicator_of_mem h, mul_one]
  · intro j _ hj
    have hn : x ∉ leaf ω (List.ofFn j) :=
      fun h' => hj (List.ofFn_injective (leaf_unique hω (by simp) h' h))
    rw [hx, Set.indicator_of_notMem hn, mul_zero]
  · simp

theorem stepVec_mem (hω : validTree ω) (D : ℕ) (a : List Bool → ℝ) :
    stepVec ω D a ∈ leafConstant ω D :=
  fun w hw => ⟨a w, (stepVec_ae hω D a).mono fun _ hx => hx w hw⟩

theorem leafConstant_repr (hω : validTree ω) {f : Lp ℝ 2 (cube d)} (hf : f ∈ leafConstant ω D) :
    ∃ a, f = stepVec ω D a := by
  have he (w : List Bool) : ∃ c : ℝ, ∀ᵐ x ∂cube d, w.length = D → x ∈ leaf ω w → f x = c := by
    by_cases hw : w.length = D
    · obtain ⟨c,hc⟩ := hf w hw
      exact ⟨c,hc.mono fun _ h _ => h⟩
    · exact ⟨0,Eventually.of_forall fun _ h => (hw h).elim⟩
  choose a ha using he
  refine ⟨a,Lp.ext ?_⟩
  filter_upwards [ae_all_iff.mpr ha,stepVec_ae hω D a,leaf_cover hω D] with x hx hg h
  obtain ⟨w,hw,hm⟩ := h
  exact (hx w hw hm).trans (hg w hw hm).symm

/-- Cell averages with the zero convention on null cells. -/
noncomputable def cellMean (ω : List Bool → Fin d × ℝ) (h : Lp ℝ 2 (cube d)) (w : List Bool) : ℝ :=
  ((cube d).real (leaf ω w))⁻¹ * ∫ x in leaf ω w, h x ∂cube d

theorem projection_formula (hω : validTree ω) (D : ℕ) (h : Lp ℝ 2 (cube d)) :
    leafProj ω D h = stepVec ω D (cellMean ω h) := by
  let f := stepVec ω D (cellMean ω h)
  have he (w : List Bool) (hw : w.length = D) : inner ℝ (h-f) (cellVec ω w) = 0 := by
    rw [inner_sub_left, cell_inner, cell_inner,
      setIntegral_congr_ae (f := fun x => f x) (g := fun _ => cellMean ω h w)
        (measurable_leaf ω w) ((stepVec_ae hω D (cellMean ω h)).mono fun _ hx => hx w hw),
      setIntegral_const, smul_eq_mul, cellMean]
    by_cases hn : cube d (leaf ω w) = 0
    · simp [Measure.real, hn, Measure.restrict_eq_zero.mpr hn]
    have hr : (cube d).real (leaf ω w) ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hn, measure_ne_top _ _⟩
    rw [mul_inv_cancel_left₀ hr, sub_self]
  have hle : (Submodule.span ℝ (leafConstant ω D)).topologicalClosure ≤
      LinearMap.ker (innerSL ℝ (h-f)).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (innerSL ℝ (h-f)).isClosed_ker
    intro g hg
    obtain ⟨a,rfl⟩ := leafConstant_repr hω hg
    change inner ℝ (h-f) (stepVec ω D a) = 0
    rw [stepVec, inner_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [inner_smul_right, he _ (by simp), mul_zero]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := (Submodule.span ℝ (leafConstant ω D)).topologicalClosure)
    (Submodule.le_topologicalClosure _ (Submodule.subset_span (stepVec_mem hω D _)))
    fun _ hw => hle hw

end SpectralPhaseTransitionGeneralizedHermiteLaw
