/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.MeanProjection

/-!
# The square-integrable kernel of a single partition tree
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ}

/-- A single term of the partition kernel, zero on cells of measure zero. -/
noncomputable def cellKernel (ω : List Bool → Fin d × ℝ) (w : List Bool)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (leaf ω w ×ˢ leaf ω w).indicator (fun _ => ((cube d).real (leaf ω w))⁻¹) p

/-- Sum of the cell kernels over all binary words of the given length. -/
noncomputable def treeKernel (D : ℕ) (ω : List Bool → Fin d × ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ i : Fin D → Bool, cellKernel ω (List.ofFn i) p

theorem measurable_treeKernel (D : ℕ) :
    Measurable (Function.uncurry (treeKernel (d := d) D)) := by
  classical
  unfold Function.uncurry treeKernel
  apply Finset.measurable_fun_sum
  intro i _
  let w := List.ofFn i
  let X := Fin d → ℝ
  let Ω := List Bool → Fin d × ℝ
  have hl := measurable_leaf_family (d := d) w
  have hl₁ := hl.preimage (show Measurable (fun p : Ω × (X × X) => (p.1,p.2.1)) by fun_prop)
  have hl₂ := hl.preimage (show Measurable (fun p : Ω × (X × X) => (p.1,p.2.2)) by fun_prop)
  have hm := ((measurable_volume_leaf (d := d) w).inv.comp
    (show Measurable (fun p : Ω × (X × X) => p.1) from measurable_fst)).indicator (hl₁.inter hl₂)
  convert hm using 1
  funext p
  simp only [cellKernel, Set.indicator_apply, Set.mem_prod, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_ofPred_eq, Function.comp_apply, w]
  rfl

variable {ω : List Bool → Fin d × ℝ}

theorem cellKernel_memLp (ω : List Bool → Fin d × ℝ) (w : List Bool) :
    MemLp (cellKernel ω w) 2 ((cube d).prod (cube d)) :=
  (memLp_const _).indicator ((measurable_leaf ω w).prod (measurable_leaf ω w)).nullMeasurableSet

theorem treeKernel_memLp (D : ℕ) (ω : List Bool → Fin d × ℝ) :
    MemLp (treeKernel D ω) 2 ((cube d).prod (cube d)) :=
  memLp_finsetSum _ fun i _ => cellKernel_memLp ω (List.ofFn i)

theorem cellKernel_energy (ω : List Bool → Fin d × ℝ) (w : List Bool) :
    ∫ p, cellKernel ω w p ^ 2 ∂(cube d).prod (cube d) ≤ 1 := by
  let c := (cube d).real (leaf ω w)
  have he (p) : cellKernel ω w p ^ 2 =
      (leaf ω w ×ˢ leaf ω w).indicator (fun _ => c⁻¹ ^ 2) p := by
    classical
    unfold cellKernel
    simp only [Set.indicator_apply, c]
    split <;> simp
  simp_rw [he]
  rw [integral_indicator ((measurable_leaf ω w).prod (measurable_leaf ω w)), setIntegral_const,
    Measure.real, Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul]
  change c * c * c⁻¹^2 ≤ 1
  by_cases hc : c = 0
  · simp [hc]
  · field_simp
    exact le_rfl

theorem treeKernel_at (hω : validTree ω) {D : ℕ} {x : Fin d → ℝ}
    {i : Fin D → Bool} (hx : x ∈ leaf ω (List.ofFn i)) (y : Fin d → ℝ) :
    treeKernel D ω (x,y) = cellKernel ω (List.ofFn i) (x,y) := by
  unfold treeKernel
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hj
  exact Set.indicator_of_notMem (fun h => hj
    (List.ofFn_injective (leaf_unique hω (by simp) h.1 hx))) _

theorem treeKernel_energy (hω : validTree ω) (D : ℕ) :
    ∫ p, treeKernel D ω p ^ 2 ∂(cube d).prod (cube d) ≤ 2 ^ D := by
  have he (p : (Fin d → ℝ) × (Fin d → ℝ)) : treeKernel D ω p ^ 2 =
      ∑ i : Fin D → Bool, cellKernel ω (List.ofFn i) p ^ 2 := by
    obtain ⟨x,y⟩ := p
    by_cases hx : ∃ i : Fin D → Bool, x ∈ leaf ω (List.ofFn i)
    · obtain ⟨i,hi⟩ := hx
      rw [treeKernel_at hω hi, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      intro j _ hj
      have hn : x ∉ leaf ω (List.ofFn j) :=
        fun h => hj (List.ofFn_injective (leaf_unique hω (by simp) h hi))
      simp [cellKernel,hn]
    push Not at hx
    simp [treeKernel,cellKernel,hx]
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => (cellKernel_memLp ω (List.ofFn i)).integrable_sq]
  refine (Finset.sum_le_sum fun i _ => cellKernel_energy ω (List.ofFn i)).trans ?_
  simp

theorem leafProj_kernel (hω : validTree ω) (D : ℕ) (h : Lp ℝ 2 (cube d)) :
    leafProj ω D h =ᵐ[cube d] fun x => ∫ y, treeKernel D ω (x,y) * h y ∂cube d := by
  rw [projection_formula hω]
  filter_upwards [leaf_cover hω D, stepVec_ae hω D (cellMean ω h)] with x hx hs
  obtain ⟨w, hw, hx⟩ := hx
  obtain ⟨i,rfl⟩ := leaf_index hw
  rw [hs _ hw hx,cellMean]
  simp_rw [treeKernel_at hω hx]
  rw [← integral_const_mul, ← integral_indicator (measurable_leaf ω _)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ leaf ω (List.ofFn i) <;> simp [cellKernel,hx,hy]

end SpectralPhaseTransitionGeneralizedHermiteLaw
