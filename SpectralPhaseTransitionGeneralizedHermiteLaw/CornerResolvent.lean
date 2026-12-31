/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CornerNorm
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Resolvent

/-!
# Endpoint contraction for the perturbed resolvent
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {m g : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure g]

theorem small_corner_mass (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ => m.real (Set.Icc (1/((n:ℝ)+1)) (1-1/((n:ℝ)+1)))ᶜ) atTop (𝓝 0) := by
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  let S := fun n => (Set.Icc (δ n) (1-δ n))ᶜ
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Antitone S := by
    intro i j hij
    have h : δ j ≤ δ i := by unfold δ; gcongr
    exact Set.compl_subset_compl.mpr (Set.Icc_subset_Icc h (by linarith))
  have hz : m (⋂ n, S n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hm] with v hv
    obtain ⟨i,hi,hj⟩ := ((hd.eventually (gt_mem_nhds hv.1)).and
      (hd.eventually (gt_mem_nhds (sub_pos.mpr hv.2)))).exists
    exact fun hx => Set.mem_iInter.mp hx i ⟨hi.le, by linarith⟩
  have ht := tendsto_measure_iInter_atTop (μ := m)
    (fun _ => measurableSet_Icc.compl.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- Restrict the resolvent equation to the two outer intervals before taking norms. -/
theorem restricted_resolvent (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    (hg : ∀ᵐ v ∂g, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) {z : ℂ}
    (R : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure)
    (hR : (z • 1 - transferOp t m) * R = transferOp t g)
    {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ 1/2) :
    ‖z‖ * ‖corners (δ*d) * R‖ ≤ m.real Set.univ * ‖corners d * R‖ +
      g.real Set.univ + 2*m.real (Set.Icc δ (1-δ))ᶜ * ‖R‖ + 2*g.real (Set.Icc δ (1-δ))ᶜ := by
  rw [← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have he : z • R h = transferOp t m (R h) + transferOp t g h := by
    apply sub_eq_iff_eq_add'.mp
    exact DFunLike.congr_fun hR h
  rw [smul_apply,mul_apply_eq_comp,← map_smul,he,map_add]
  refine (norm_add_le _ _).trans ((add_le_add
    (corner_step hm t hδ hd hd' (R h)) (corner_step hg t hδ hd hd' h)).trans ?_)
  have h₁ : ‖corners d (R h)‖ ≤ ‖corners d * R‖ * ‖h‖ := (corners d * R).le_opNorm h
  grw [h₁,corners_le d h,R.le_opNorm h]
  exact le_of_eq (by ring)

/-- A single small projection suffices, without taking powers of the transfer operator. -/
theorem corner_contraction (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    (hg : ∀ᵐ v ∂g, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) {z : ℂ}
    (hz : 1 < ‖z‖) (hs : m.real Set.univ + g.real Set.univ = 1)
    (R : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure)
    (hR : (z • 1 - transferOp t m) * R = transferOp t g) :
    ∃ c : ℝ, 0 < c ∧ ‖corners c * R‖ < 1 := by
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto (fun n => 2*m.real (Set.Icc (δ n) (1-δ n))ᶜ * ‖R‖ +
      2*g.real (Set.Icc (δ n) (1-δ n))ᶜ) atTop (𝓝 0) := by
    simpa [δ] using (((small_corner_mass hm).const_mul 2).mul_const ‖R‖).add
      ((small_corner_mass hg).const_mul 2)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually (gt_mem_nhds (sub_pos.mpr hz))).and
    (hd.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)))).exists
  have hp : 0 < δ i := by unfold δ; positivity
  let d := fun n : ℕ => δ i ^ n * (1/2:ℝ)
  have hb (n : ℕ) : 0 < d n ∧ d n ≤ 1/2 :=
    ⟨by unfold d; positivity, mul_le_of_le_one_left (by norm_num) (pow_le_one₀ hp.le hi'.le)⟩
  by_contra! hn
  let a := fun n => ‖corners (d n) * R‖
  let b := sInf (Set.range a)
  have hlow : 1 ≤ b := le_csInf (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact hn _ (hb n).1)
  have hbd : BddBelow (Set.range a) := ⟨0,by rintro _ ⟨n,rfl⟩; exact norm_nonneg _⟩
  have hz' : 0 < ‖z‖ := zero_lt_one.trans hz
  have hx (n : ℕ) := restricted_resolvent hm hg t R hR hp (hb n).1 (hb n).2
  let e := 2*m.real (Set.Icc (δ i) (1-δ i))ᶜ * ‖R‖ + 2*g.real (Set.Icc (δ i) (1-δ i))ᶜ
  have he : e < ‖z‖ - 1 := hi
  have hx' : ‖z‖ * b - e ≤ b := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨n,rfl⟩
    have hl : b ≤ a (n+1) := csInf_le hbd (Set.mem_range_self _)
    have hn' : 1 ≤ a n := hn _ (hb n).1
    have h₁ := mul_le_mul_of_nonneg_left hl hz'.le
    have h₂ := mul_le_mul_of_nonneg_left hn' (measureReal_nonneg (μ := g) (s := Set.univ))
    have hd' : d (n+1) = δ i * d n := by unfold d; rw [pow_succ']; ring
    unfold a at *
    rw [hd'] at h₁
    unfold e
    nlinarith [hx n,congrArg (fun q => q * ‖corners (d n) * R‖) hs]
  nlinarith

end SpectralPhaseTransitionGeneralizedHermiteLaw
