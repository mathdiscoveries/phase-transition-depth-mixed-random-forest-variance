/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Projection
public import SpectralPhaseTransitionGeneralizedHermiteLaw.KernelNorm

/-!
# Strong measurability and expectation of random leaf projections
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem stronglyMeasurable_from_inner {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace Y] {f : Y → E}
    (hf : ∀ h, Measurable fun y => inner ℝ h (f y)) : StronglyMeasurable f := by
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℝ E
  have ho := b.orthonormal
  rw [hb] at ho
  have : Countable w := (countable_orthonormal ho).to_subtype
  apply stronglyMeasurable_of_tendsto (f := fun s : Finset w => fun y =>
    ∑ i ∈ s, b.repr (f y) i • b i) atTop
  · intro s
    simp_rw [b.repr_apply_apply]
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (hf (b i)).stronglyMeasurable.smul stronglyMeasurable_const
  exact tendsto_pi_nhds.mpr fun y => b.hasSum_repr (f y)

variable {d : ℕ}

theorem measurable_volume_leaf (w : List Bool) :
    Measurable (fun ω : List Bool → Fin d × ℝ => (cube d).real (leaf ω w)) :=
  (measurable_measure_prodMk_left (ν := cube d) (measurable_leaf_family w)).ennreal_toReal

theorem measurable_cell_integral (w : List Bool) (h : Lp ℝ 2 (cube d)) :
    Measurable (fun ω => ∫ x in leaf ω w, h x ∂cube d) := by
  simp_rw [← integral_indicator (measurable_leaf _ _)]
  exact (((Lp.stronglyMeasurable h).comp_measurable measurable_snd).indicator
    (measurable_leaf_family w)).integral_prod_right'.measurable

theorem stronglyMeasurable_cell (w : List Bool) :
    StronglyMeasurable (fun ω : List Bool → Fin d × ℝ => cellVec ω w) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  apply stronglyMeasurable_from_inner
  intro h
  simp_rw [cell_inner]
  exact measurable_cell_integral w h

theorem measurable_steps (D : ℕ) (h : Lp ℝ 2 (cube d)) :
    StronglyMeasurable (fun ω => stepVec ω D (cellMean ω h)) := by
  unfold stepVec cellMean
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (((measurable_volume_leaf _).inv.mul (measurable_cell_integral _ h)).stronglyMeasurable.smul
      (stronglyMeasurable_cell _))

variable [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem integrable_leafProj (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (D : ℕ) (h : Lp ℝ 2 (cube d)) :
    Integrable (fun ω => leafProj ω D h) (treeLaw d ν) := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  refine Integrable.of_bound (C := ‖h‖) ?_ (Eventually.of_forall fun ω =>
    Submodule.norm_starProjection_apply_le _ _)
  exact (measurable_steps D h).aestronglyMeasurable.congr
    ((validTree_ae hν).mono fun ω hω => (projection_formula hω D h).symm)

theorem forest_expectation (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (D : ℕ) (h : Lp ℝ 2 (cube d)) :
    forestOp d ν D h = ∫ ω, leafProj ω D h ∂treeLaw d ν := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  let F : Lp ℝ 2 (cube d) →ₗ[ℝ] Lp ℝ 2 (cube d) := {
    toFun := fun g => ∫ ω, leafProj ω D g ∂treeLaw d ν
    map_add' := fun x y => by
      simp_rw [map_add]
      rw [integral_add (integrable_leafProj hν D x) (integrable_leafProj hν D y)]
    map_smul' := fun c x => by simp [integral_smul] }
  have hb (g) : ‖F g‖ ≤ 1 * ‖g‖ := by
    rw [one_mul]
    exact (norm_integral_le_of_norm_le_const
      (μ := treeLaw d ν) (f := fun ω => leafProj ω D g)
      (Eventually.of_forall fun _ => Submodule.norm_starProjection_apply_le _ g)).trans
        (by simp)
  have he : forestOp d ν D = F.mkContinuous 1 hb := clmOf_eq _ fun _ => rfl
  rw [he]
  rfl

end SpectralPhaseTransitionGeneralizedHermiteLaw
