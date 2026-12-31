/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CellMoments

/-!
# Factoring the moments of a random cell along its path
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d D : ℕ}

/-- Relative length of the selected child. -/
noncomputable def sideLength (b : Bool) (v : ℝ) : ℝ := if b then 1-v else v

theorem sideLength_measurable (b : Bool) : Measurable (sideLength b) := by
  cases b <;> unfold sideLength <;> simp <;> fun_prop

theorem sideLength_mem (b : Bool) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    sideLength b v ∈ Set.Ioo (0:ℝ) 1 := by
  cases b
  · exact hv
  · exact ⟨sub_pos.mpr hv.2,sub_lt_self _ hv.1⟩

theorem boxVol_child (ω : List Bool → Fin d × ℝ) (b : Bool) (w : List Bool) :
    boxVol ω (b::w) = sideLength b (ω w).2 * boxVol ω w := by
  let c := (ω w).1
  unfold boxVol
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
    ← Finset.mul_prod_erase Finset.univ (fun i => (nodeBox ω w).2 i - (nodeBox ω w).1 i)
      (Finset.mem_univ c), ← mul_assoc]
  congr 1
  · cases b <;> simp only [nodeBox, cutBox, sideLength, c, Bool.false_eq_true, ↓reduceIte,
      Function.update_self] <;> ring
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hn : i ≠ (ω w).1 := (Finset.mem_erase.mp hi).1
    cases b <;> simp [nodeBox,cutBox,Function.update_of_ne hn]

/-- The parent of the child indexed by the given position in the reversed word. -/
def pathNode (w : Fin D → Bool) (i : Fin D) := (List.ofFn w).drop (i.val + 1)

theorem pathNode_injective (w : Fin D → Bool) : Function.Injective (pathNode w) := by
  intro i j he
  have h := congrArg List.length he
  simp only [pathNode,List.length_drop,List.length_ofFn] at h
  omega

theorem boxVol_path (ω : List Bool → Fin d × ℝ) (w : Fin D → Bool) :
    boxVol ω (List.ofFn w) = ∏ i, sideLength (w i) (ω (pathNode w i)).2 := by
  induction D with
  | zero => simp [boxVol,nodeBox]
  | succ D ih =>
    rw [Fin.prod_univ_succ,List.ofFn_succ,boxVol_child,ih]
    simp [pathNode, List.ofFn_succ]

variable [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem path_moment (ν : Measure ℝ) [IsProbabilityMeasure ν] (w : Fin D → Bool) (n : ℕ) :
    (∫ ω, boxVol ω (List.ofFn w)^(n+1) ∂treeLaw d ν) =
      ∏ i, ∫ v, sideLength (w i) v ^ (n+1) ∂ν := by
  have he : iIndepFun (fun i (ω : List Bool → Fin d × ℝ) => ω i) (treeLaw d ν) :=
    iIndepFun_infinitePi (P := fun _ : List Bool => nodeLaw d ν) (X := fun _ x => x) (by fun_prop)
  let g := fun i (c : Fin d × ℝ) => sideLength (w i) c.2 ^ (n+1)
  have hg (i) : Measurable (g i) := ((sideLength_measurable _).comp measurable_snd).pow_const _
  have hind := (he.precomp (pathNode_injective w)).comp g hg
  simp_rw [boxVol_path, ← Finset.prod_pow]
  refine (hind.integral_fun_prod_eq_prod_integral
    (fun i => ((hg i).comp (measurable_pi_apply _)).aestronglyMeasurable)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm := measurePreserving_eval_infinitePi (fun _ : List Bool => nodeLaw d ν) (pathNode w i)
  change (∫ ω, g i (ω (pathNode w i)) ∂treeLaw d ν) = _
  have h := integral_map (μ := Measure.infinitePi fun _ : List Bool => nodeLaw d ν) hm.measurable.aemeasurable (hg i).aestronglyMeasurable
  rw [hm.map_eq] at h
  refine h.symm.trans ?_
  unfold nodeLaw g
  rw [integral_fun_snd (fun v => sideLength (w i) v ^ (n+1)),probReal_univ,one_smul]

theorem boxVol_integrable (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (w : Fin D → Bool) (n : ℕ) :
    Integrable (fun ω => boxVol ω (List.ofFn w)^(n+1)) (treeLaw d ν) := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  apply Integrable.of_bound (C := 1)
  · have hm := measurable_nodeBox (d := d) (List.ofFn w)
    unfold boxVol
    exact ((Finset.measurable_fun_prod _ fun i _ =>
      ((measurable_pi_apply i).comp hm.snd).sub ((measurable_pi_apply i).comp hm.fst)).pow_const
        (n+1)).aestronglyMeasurable
  filter_upwards [validTree_ae hν] with ω hω
  rw [Real.norm_of_nonneg (pow_nonneg (boxVol_pos hω _).le _)]
  refine pow_le_one₀ (boxVol_pos hω _).le ?_
  rw [boxVol_path]
  exact Finset.prod_le_one₀ (fun _ _ => (sideLength_mem _ (hω _)).1.le)
    (fun _ _ => (sideLength_mem _ (hω _)).2.le)

end SpectralPhaseTransitionGeneralizedHermiteLaw
