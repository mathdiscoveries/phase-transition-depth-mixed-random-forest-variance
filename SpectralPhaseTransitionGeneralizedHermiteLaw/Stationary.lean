/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Threshold

/-!
# Existence of the tilted stationary probability by monotone affine iteration
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Prepending an independent coordinate to an iid sequence preserves its law. -/
theorem prepend_law {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun p => fun n : ℕ => Nat.casesOn n p.1 p.2) =
      Measure.infinitePi fun _ : ℕ => μ := by
  let F := fun (p : X × (ℕ → X)) (n : ℕ) => Nat.casesOn (motive := fun _ => X) n p.1 p.2
  have hm : Measurable F := Measurable.of_eval fun n => by
    cases n
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  apply Measure.eq_infinitePi
  intro s t ht
  let I := (s.erase 0).image Nat.pred
  have hi (j : ℕ) : j ∈ I ↔ j+1 ∈ s := by
    simp only [I, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨i, ⟨hi, his⟩, he⟩
      rwa [← he, show i.pred + 1 = i from Nat.succ_pred_eq_of_ne_zero hi]
    · exact fun hj => ⟨j+1, ⟨by omega, hj⟩, rfl⟩
  have he : F ⁻¹' Set.pi (↑s) t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi (↑I) (fun j => t (j+1)) := by
    ext p
    constructor
    · intro h
      refine ⟨?_, fun j hj => h (j+1) ((hi j).mp hj)⟩
      split_ifs with h0
      · exact h 0 h0
      · exact Set.mem_univ _
    · rintro ⟨h0, hj⟩ (_ | j) h
      · rwa [ite_eq_left (show 0 ∈ s from h)] at h0
      · exact hj j ((hi j).mpr h)
  have hp : ∏ j ∈ I, μ (t (j+1)) = ∏ j ∈ s.erase 0, μ (t j) := by
    have heq : I.image Nat.succ = s.erase 0 := by
      ext j
      cases j <;> simp [hi]
    rw [← heq, Finset.prod_image Nat.succ_injective.injOn]
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), he,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht _), hp]
  split_ifs with h0
  · exact Finset.mul_prod_erase s (fun i => μ (t i)) h0
  · simp [Finset.erase_eq_of_notMem h0]

/-- Finite compositions applied to zero. Clipping off the support gives a monotone
sequence in the unit interval on the entire sample space. -/
noncomputable def affineIter : ℕ → (ℕ → ℝ × ℝ) → ℝ
  | 0, _ => 0
  | n+1, w => min 1 (max 0 ((w 0).1 + max 0 (w 0).2 * affineIter n (fun j => w (j+1))))

theorem measurable_affineIter (n : ℕ) : Measurable (affineIter n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have he : Measurable (fun w : ℕ → ℝ × ℝ => affineIter n (fun j => w (j+1))) :=
      ih.comp (Measurable.of_eval fun j => measurable_pi_apply _)
    simp only [show affineIter (n+1) = fun w =>
      min 1 (max 0 ((w 0).1 + max 0 (w 0).2 * affineIter n (fun j => w (j+1)))) from rfl]
    fun_prop

theorem affineIter_range (n : ℕ) (w : ℕ → ℝ × ℝ) : affineIter n w ∈ Set.Icc (0 : ℝ) 1 := by
  cases n
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem affineIter_limit (w : ℕ → ℝ × ℝ) :
    Tendsto (fun n => affineIter n w) atTop (𝓝 (⨆ n, affineIter n w)) := by
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro n
    induction n generalizing w with
    | zero => exact (affineIter_range 1 w).1
    | succ n ih =>
      simp only [affineIter]
      exact min_le_min le_rfl (max_le_max le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (ih _) (le_max_left _ _))))
  · exact ⟨1, by rintro _ ⟨i,rfl⟩; exact (affineIter_range i w).2⟩

theorem stationary_exists {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) : ∃ μ, IsStationary ν μ := by
  have := isProbabilityMeasure_tiltedLaw hν
  let μ := Measure.infinitePi fun _ : ℕ => tiltedLaw ν
  let X := fun w : ℕ → ℝ × ℝ => ⨆ n, affineIter n w
  have hX : Measurable X := measurable_of_tendsto_metrizable measurable_affineIter
    (tendsto_pi_nhds.mpr affineIter_limit)
  have hXr (w) : X w ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (affineIter_limit w) (Eventually.of_forall fun n => affineIter_range n w)
  have hμ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  refine ⟨μ.map X, ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_, ?_⟩
  · rw [Measure.map_apply hX measurableSet_Icc, show X ⁻¹' Set.Icc 0 1 = Set.univ from Set.eq_univ_of_forall hXr, measure_univ]
  let F := fun (p : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) (n : ℕ) =>
    Nat.casesOn (motive := fun _ => ℝ × ℝ) n p.1 p.2
  have hm : Measurable F := Measurable.of_eval fun n => by
    cases n
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hprod : (tiltedLaw ν).prod (μ.map X) = ((tiltedLaw ν).prod μ).map (Prod.map id X) := by
    simpa using Measure.map_prod_map (tiltedLaw ν) μ measurable_id hX
  have hc : ((tiltedLaw ν).prod μ).map F = μ := prepend_law _
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← hc, Measure.map_map hX hm]
  apply Measure.map_congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μ)).ae (ae_tiltedLaw hν)] with p hp
  change p.1.1 + p.1.2 * X p.2 = X (F p)
  have ht : Tendsto (fun n => affineIter (n+1) (F p)) atTop (𝓝 (X (F p))) :=
    (affineIter_limit _).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n => affineIter (n+1) (F p)) atTop
      (𝓝 (min 1 (max 0 (p.1.1 + max 0 p.1.2 * X p.2)))) :=
    tendsto_const_nhds.min (tendsto_const_nhds.max
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (affineIter_limit p.2))))
  obtain ⟨h0, hl, _, hu⟩ := hp
  have hl' := hl.le
  obtain ⟨hx0, hx1⟩ := hXr p.2
  rw [← tendsto_nhds_unique h1 ht, max_eq_right hl',
    max_eq_right (add_nonneg h0 (mul_nonneg hl' hx0)), min_eq_right (by nlinarith)]

end SpectralPhaseTransitionGeneralizedHermiteLaw
