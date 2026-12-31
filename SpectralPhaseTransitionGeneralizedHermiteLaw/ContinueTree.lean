/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ContinueAxis

/-!
# A recursion for averaged products over the axes
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem average_split (u : List Bool) (F : (List Bool → Fin d × ℝ) → ℝ≥0∞)
    (hF : Measurable F) (H : Fin d → (List Bool → Fin d × ℝ) → ℝ≥0∞)
    (hH : ∀ i, Measurable (H i))
    (h : ∀ᵐ ω ∂treeLaw d ν, ∀ i, (∫⁻ v, F (Function.update ω u (i,v)) ∂ν) = H i ω) :
    (∫⁻ ω, F ω ∂treeLaw d ν) =
      ∑ i, (∫⁻ ω, H i ω ∂treeLaw d ν) * (d : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  have hr := resample_law (nodeLaw d ν) u
  let G := fun p : (List Bool → Fin d × ℝ) × (Fin d × ℝ) => F (Function.update p.1 u p.2)
  have hm : Measurable G := hF.comp hr.measurable
  have he : ∫⁻ ω, F ω ∂treeLaw d ν =
      ∫⁻ p, G p ∂(treeLaw d ν).prod (nodeLaw d ν) := by
    conv_lhs => unfold treeLaw; rw [← hr.map_eq,lintegral_map hF hr.measurable]
    rfl
  rw [he,lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ ω, ∑ i, H i ω * (d : ℝ≥0∞)⁻¹ ∂treeLaw d ν := by
      apply lintegral_congr_ae
      filter_upwards [h] with ω hω
      have hg : Measurable (fun a => G (ω,a)) := hm.comp (measurable_prodMk_left (x:=ω))
      rw [nodeLaw,lintegral_prod _ hg.aemeasurable,lintegral_fintype]
      simp [G,hω,uniformOn_univ]
    _ = _ := by
      rw [lintegral_finsetSum _ (f := fun i ω => H i ω * (d : ℝ≥0∞)⁻¹) (fun i _ => (hH i).mul measurable_const)]
      exact Finset.sum_congr rfl fun i _ => lintegral_mul_const _ (hH i)

/-- Mean of the continued contributions over a full level. -/
noncomputable def continuedLevel (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : Fin d → ℕ)
    (D : ℕ) (x y : Fin d → ℝ) :=
  ∑ w : Fin D → Bool, ∫⁻ ω, continuedCell ν k (List.ofFn w) x y ω ∂treeLaw d ν

theorem continued_succ (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (k : Fin d → ℕ) (D : ℕ) (x y : Fin d → ℝ) :
    continuedLevel ν k (D+1) x y =
      ∑ i, continuedLevel ν (bump k i) D x y * (d:ℝ≥0∞)⁻¹ := by
  unfold continuedLevel
  simp_rw [Finset.sum_mul]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (D+1) => Bool)),
    Fintype.sum_prod_type_right]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool,add_comm]
  simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  let u := List.ofFn w
  have hm (l) := measurable_continuedCell ν k l x y
  rw [← lintegral_add_left (hm (false::u))]
  refine average_split u _ ((hm _).add (hm _)) _ (fun i =>
    measurable_continuedCell ν (bump k i) u x y) ?_
  filter_upwards [validTree_ae hν] with ω hω i
  exact continued_axis hν hω k u x y i

end SpectralPhaseTransitionGeneralizedHermiteLaw
