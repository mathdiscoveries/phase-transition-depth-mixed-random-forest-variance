/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.CutPhase
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CutMass
public import SpectralPhaseTransitionGeneralizedHermiteLaw.PositiveBlock
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# The two-step high-frequency estimate
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)
variable {ν m : Measure ℝ} [IsProbabilityMeasure ν] [IsFiniteMeasure m]

/-- Split off one masked branch without taking an absolute value of a difference. -/
theorem side_controls (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hle : m ≤ ν) {P : Op} (hp : Controls P P) (hp' : Controls (1-P) (1-P)) (c t : ℝ) :
    let L := fun u => P * (transferOp u m * (1 - corners c))
    Controls (L 0) (L t) ∧ Controls (transferOp 0 ν - L 0) (transferOp t ν - L t) := by
  have hm := hν.filter_mono (ae_mono hle)
  have hn : ∀ᵐ a ∂ν-m, a ∈ Set.Ioo (0:ℝ) 1 := hν.filter_mono (ae_mono Measure.sub_le)
  obtain ⟨hc,hc'⟩ := controls_central c
  intro L
  refine ⟨hp.mul ((controls_transfer hm t).mul hc),?_⟩
  have he (u : ℝ) : transferOp u ν - L u =
      transferOp u (ν-m) + (1-P) * transferOp u m + P * (transferOp u m * corners c) := by
    have h := transfer_add hn hm u
    rw [Measure.sub_add_cancel_of_le hle] at h
    rw [h]
    unfold L
    simp only [sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [he,he]
  exact ((controls_transfer hn t).add (hp'.mul (controls_transfer hm t))).add
    (hp.mul ((controls_transfer hm t).mul hc'))

omit [IsProbabilityMeasure ν] in
/-- Combine phase conjugation with compactness on both sides of the multiplier. -/
theorem opposite_decay (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    {a b c e A : ℝ} (hc : 0 < c) (he : 0 < e) (hb : m ≤ ENNReal.ofReal A • unitMeasure)
    (hv : ∀ᵐ v ∂m, v ∈ Set.Ioo a b)
    {P Q : Op} (hp : ∀ h : E, P h =ᵐ[unitMeasure] (Set.Iio a).indicator h)
    (hq : ∀ h : E, Q h =ᵐ[unitMeasure] (Set.Ioi b ∩ Set.Icc e (1-e)).indicator h) :
    let L := fun t => P * (transferOp t m * (1 - corners e))
    let R := fun t => Q * (transferOp t m * (1 - corners c))
    IsCompactOperator (L 0 * R 0) ∧
      Tendsto (fun t => L t * R t) (Bornology.cobounded ℝ) (𝓝 0) := by
  intro L R
  have hl : IsCompactOperator (L 0) := (central_compact hb hm he 0).clm_comp P
  have hr : IsCompactOperator (R 0) := (central_compact hb hm hc 0).clm_comp Q
  refine ⟨hr.clm_comp (L 0),?_⟩
  obtain ⟨M,hM,hM'⟩ := length_multiplier (f:=id) measurable_id
  obtain ⟨N,hN,hN'⟩ := length_multiplier (f:=fun x => 1-x) (by fun_prop)
  have hw := compact_oscillation hl hr (W:=fun t => M (-t) * N t)
    (fun t => (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hM _)).trans (hN _)))
    (logit_weak hM' hN')
  rw [tendsto_zero_iff_norm_tendsto_zero] at hw ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hw
  intro t
  have hl' : L t = M t * L 0 * M (-t) :=
    single_phase hm measurable_id (hv.mono fun v h => Or.inl ⟨rfl,fun x hx =>
      lt_trans (show x < a from hx) h.1⟩) hp hM' e t
  have hr' : R t = N t * R 0 * N (-t) :=
    single_phase hm (f:=fun x => 1-x) (by fun_prop) (hv.mono fun v h => Or.inr
      ⟨rfl,fun x hx => lt_trans h.2 hx.1⟩) hq hN' c t
  rw [hl',hr',show M t * L 0 * M (-t) * (N t * R 0 * N (-t)) =
      M t * (L 0 * (M (-t) * N t) * R 0) * N (-t) by simp only [mul_assoc]]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hN _)).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hM _))))

/-- The uniform power estimate used outside the local Gaussian integral in Proposition 3.3. -/
theorem exterior_bound (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hf : 0 < acMass ν) (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R C : ℝ, 1 < R ∧ R < growthFactor ν ∧ 1 ≤ C ∧
      ∀ t ∉ Metric.closedBall (0:ℝ) δ, ∀ n : ℕ, ‖transferOp t ν ^ n‖ ≤ C * R^n := by
  have hz := (vector_region hν hs).self_of_nhds
  obtain ⟨c,hc,hc',hh⟩ := nonzero_central_mass (vector_equations hν 0 hz.1 hz.2).1
  obtain ⟨u,a,b,e,A,hu,hu',hA,hv,_,_,he,ha,hb,hl,hr⟩ := narrow_cut hν hf hc
  have : IsFiniteMeasure u := ⟨(hu Set.univ).trans_lt (measure_lt_top ν _)⟩
  obtain ⟨P,hp,hp₁,hp₂⟩ := mask_exists (measurableSet_Iio (a:=a))
  obtain ⟨Q,hq,hq₁,hq₂⟩ := mask_exists (measurableSet_Ioi (a:=b) |>.inter
    (measurableSet_Icc (a:=e) (b:=1-e)))
  have hm := hν.filter_mono (ae_mono hu)
  let L := fun t => P * (transferOp t u * (1 - corners e))
  let R := fun t => Q * (transferOp t u * (1 - corners c))
  let U := fun t => transferOp t ν
  let K := fun t => L t * R t
  have hn : K 0 (localVector ν 0) ≠ 0 := opposite_mass hm hu' hc he ha hb hl hr hc' hv hp hq hh
  obtain ⟨hk,ht⟩ := opposite_decay hm hc he hA hv hp hq
  let B := U 0 ^ 2 - K 0
  have hctl (t : ℝ) : Controls B (U t ^ 2 - K t) := by
    obtain ⟨h₁,h₂⟩ := side_controls hν hu hp₁ hp₂ e t
    have h₃ := (side_controls hν hu hq₁ hq₂ c t).2
    have heq (s : ℝ) : U s ^ 2 - K s = (U s - L s) * U s + L s * (U s - R s) := by
      unfold K
      rw [sq,sub_mul,mul_sub]
      abel
    unfold B
    rw [heq,heq]
    exact (h₂.mul (controls_transfer hν t)).add (h₁.mul h₃)
  have hpos : Controls (K 0) (K 0) :=
    (side_controls hν hu hp₁ hp₂ e 0).1.mul (side_controls hν hu hq₁ hq₂ c 0).1
  have hrad := block_radius hν hs (hctl 0) hpos (sub_add_cancel _ _) hn hk
  obtain ⟨p,hp',r,hr',hr'',h⟩ := strict_block (one_lt_growthFactor hν) hrad hctl ht
  exact exterior_of_block hν hf hs hp' hr' hr'' h δ hδ


end SpectralPhaseTransitionGeneralizedHermiteLaw
