/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.AwayPowers
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Domination

/-!
# Positive comparison of transfer blocks
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)

/-- An absolute bound in terms of the zero-frequency operator, stable under composition. -/
def Controls (B T : Op) : Prop :=
  ∀ ⦃h g : E⦄, (∀ᵐ x ∂unitMeasure, ‖h x‖ ≤ (g x).re) →
    ∀ᵐ x ∂unitMeasure, ‖T h x‖ ≤ (B g x).re

variable {B T F G : Op}

theorem Controls.add (h : Controls B T) (h' : Controls F G) : Controls (B+F) (T+G) := by
  intro f g he
  rw [add_apply,add_apply]
  filter_upwards [h he,h' he,Lp.coeFn_add (T f) (G f),Lp.coeFn_add (B g) (F g)]
    with x hx hy ha hb
  rw [ha,hb,Pi.add_apply,Pi.add_apply,Complex.add_re]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem Controls.mul (h : Controls B T) (h' : Controls F G) : Controls (B*F) (T*G) :=
  fun _ _ he => h (h' he)

theorem Controls.pow (h : Controls B T) (n : ℕ) : Controls (B^n) (T^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact fun _ _ he => he
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem absolute_vector (h : E) :
    ∃ g : E, g =ᵐ[unitMeasure] (fun x => (‖h x‖ : ℂ)) ∧ ‖g‖ ≤ ‖h‖ := by
  let G := fun x => (‖h x‖:ℂ)
  have hg : MemLp G 2 unitMeasure := by
    have hh := (Lp.stronglyMeasurable h).measurable
    apply (Lp.memLp h).mono (by unfold G; fun_prop)
    exact Eventually.of_forall fun x => by simp [G]
  refine ⟨hg.toLp G,hg.coeFn_toLp,Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]
  simp [G]

theorem Controls.opNorm (h : Controls B T) : ‖T‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  obtain ⟨g,he,hn⟩ := absolute_vector f
  have ha := h (h:=f) (g:=g) (he.mono fun x hx => by simp [hx])
  exact (Lp.norm_le_norm_of_ae_le (ha.mono fun _ hx => hx.trans (Complex.re_le_norm _))).trans
    ((B.le_opNorm g).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))

theorem controls_transfer {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : ∀ᵐ x ∂m, x ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    Controls (transferOp 0 m) (transferOp t m) :=
  fun _ _ he => transfer_domination le_rfl (ae_iff.mp hm) t he

/-- Pass from a positive comparison for the complement of a vanishing term
to one strict finite power bound. -/
theorem strict_block {U K : ℝ → Op} {A : ℝ} (hA : 1 < A)
    (hb : spectralRadius ℂ B < ENNReal.ofReal (A^2))
    (he : ∀ t, Controls B (U t ^ 2 - K t))
    (hk : Tendsto K (Bornology.cobounded ℝ) (𝓝 0)) :
    ∃ p : ℕ, 0 < p ∧ ∃ R : ℝ, 1 < R ∧ R < A ∧
      ∀ᶠ t in Bornology.cobounded ℝ, ‖U t ^ p‖ ≤ R^p := by
  obtain ⟨n,hn,hb'⟩ := exists_block B (by positivity) hb
  rw [← pow_mul] at hb'
  have hl : ∀ᶠ r in 𝓝[<] A, ‖B^n‖ < r^(2*n) :=
    mem_nhdsWithin_of_mem_nhds (((continuous_id.pow (2*n)).tendsto A).eventually (lt_mem_nhds hb'))
  have he₁ : ∀ᶠ r in 𝓝[<] A, r < A := self_mem_nhdsWithin
  have he₂ : ∀ᶠ r in 𝓝[<] A, 1 < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hA)
  obtain ⟨R,hR,hR',hR''⟩ := (he₁.and (he₂.and hl)).exists
  refine ⟨2*n,by omega,R,hR',hR,?_⟩
  -- Bound the binomial expansion by scalar norms for the small perturbation.
  have hd : Tendsto (fun t => (‖B‖ + ‖K t‖)^n - ‖B‖^n) (Bornology.cobounded ℝ) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=‖B‖)).add hk.norm).pow n).sub_const (‖B‖^n)
  filter_upwards [hd.eventually (gt_mem_nhds (sub_pos.mpr (show ‖B^n‖ < R^(2*n) from hR'')))]
    with t h
  rw [pow_mul]
  let F := U t ^ 2 - K t
  have hf := (he t).opNorm
  have : Nontrivial E := ⟨unitOne,0,fun h => one_ne_zero (α := ℂ) (spatialMass_unit.symm.trans (by rw [h,map_zero]))⟩
  have hdiff (m : ℕ) : ‖(F+K t)^m - F^m‖ ≤ (‖B‖ + ‖K t‖)^m - ‖B‖^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ,show (F+K t)^m * (F+K t) - F^m * F =
          ((F+K t)^m - F^m) * F + (F+K t)^m * K t by rw [mul_add,sub_mul]; abel]
      refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      refine (add_le_add (mul_le_mul ih hf (norm_nonneg _) ((norm_nonneg _).trans ih))
        (mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_add_le F _).trans (add_le_add hf le_rfl)) _)) (norm_nonneg _))).trans_eq ?_
      ring
  have hle := (norm_le_norm_sub_add ((F+K t)^n) (F^n)).trans
    (add_le_add (hdiff n) ((he t).pow n).opNorm)
  rw [show F + K t = U t ^ 2 by unfold F; abel] at hle
  exact hle.trans (by linarith)



theorem exterior_of_block {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {p : ℕ} (hp : 0 < p) {r : ℝ} (hr : 1 < r) (hr' : r < growthFactor ν)
    (hu : ∀ᶠ t in Bornology.cobounded ℝ, ‖transferOp t ν ^ p‖ ≤ r^p)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R C : ℝ, 1 < R ∧ R < growthFactor ν ∧ 1 ≤ C ∧
      ∀ t ∉ Metric.closedBall (0:ℝ) δ, ∀ n : ℕ, ‖transferOp t ν ^ n‖ ≤ C * R^n := by
  rw [Metric.cobounded_eq_cocompact] at hu
  obtain ⟨s,hc,ha⟩ := mem_cocompact.mp hu
  obtain ⟨R,C,hR,hR',hC,h⟩ := compact_away hν hf hs
    (hc.inter_right (show IsOpen (Metric.ball (0:ℝ) δ) from Metric.isOpen_ball).isClosed_compl)
    (fun h => h.2 (Metric.mem_ball_self hδ))
  refine ⟨max R r,max C (2^p),lt_max_of_lt_left hR,max_lt hR' hr',
    hC.trans (le_max_left _ _),fun t ht n => ?_⟩
  have hRp := zero_lt_one.trans hR
  have hrp := zero_lt_one.trans hr
  have hCp := zero_le_one.trans hC
  by_cases hts : t ∈ s
  · exact (h t ⟨hts,fun h => ht (Metric.ball_subset_closedBall h)⟩ n).trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (zero_le_one.trans hR.le)
        (le_max_left _ _) _) (by positivity) (by positivity))
  have ht' : ‖transferOp t ν‖ ≤ 2 := by
    have hb := transfer_norm_le (ae_iff.mp hν) t
    rw [measure_univ,ENNReal.toReal_one,mul_one] at hb
    exact hb.trans (by norm_num [Real.sqrt_le_iff])
  exact (block_power _ hr.le (by norm_num : (1:ℝ) ≤ 2) ht' hp (ha hts) n).trans
    (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (zero_le_one.trans hr.le)
      (le_max_right _ _) _) (by positivity) (by positivity))


end SpectralPhaseTransitionGeneralizedHermiteLaw
