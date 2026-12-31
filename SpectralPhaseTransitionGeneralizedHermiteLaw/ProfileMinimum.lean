/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProfileLimit
public import SpectralPhaseTransitionGeneralizedHermiteLaw.MinimumLimit

/-!
# Positive definiteness and the minimum of the supercritical circle form
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

local notation "π" => Real.pi

theorem circleForm_positive {R : ℝ} (hR : 0 < R) {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ t, 0 ≤ w t) (hp : ∃ t ∈ Set.Ioo (-π) π, 0 < w t)
    {q : ℝ[X]} (hq : q ≠ 0) : 0 < circleForm R w q := by
  have hπ : -π < π := by linarith [Real.pi_pos]
  have hc : Continuous fun z : ℂ => aeval z q := q.differentiable_aeval.continuous
  have he : circleForm R w q = (2*π)⁻¹ * ∫ t in (-π)..π,
      ‖aeval (circleMap 0 R t) q‖^2 * w t := by simp only [circleForm,circleMap_zero]
  rw [he]
  apply mul_pos (by positivity)
  refine intervalIntegral.integral_pos hπ
    (((hc.comp (by unfold circleMap; fun_prop)).norm.pow 2).mul hw).continuousOn
    (fun t _ => mul_nonneg (sq_nonneg _) (hn t)) ?_
  by_contra! hz
  obtain ⟨t,ht,ht'⟩ := hp
  have hmem : Set.Ioo (-π) π ∩ {x | 0 < w x} ∈ 𝓝 t :=
    inter_mem (Ioo_mem_nhds ht.1 ht.2) (hw.continuousAt.eventually (Ioi_mem_nhds ht'))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hmem
  rw [Real.ball_eq_Ioo] at hd
  have hb : Set.Ico t (t+δ) ⊆ Set.Ioo (-π) π ∩ {x | 0 < w x} :=
    fun x hx => hd ⟨(sub_lt_self _ hδ).trans_le hx.1,hx.2⟩
  have hin := injOn_circleMap_of_abs_sub_le' (c:=0) (R:=R) hR.ne'
    (a:=-π) (b:=π) (by linarith)
  apply hq
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ ((Set.Ico_infinite (lt_add_of_pos_right t hδ)).image
    (hin.mono fun x hx => Set.Ioo_subset_Ico_self (hb hx).1))
  rintro _ ⟨x,hx,rfl⟩
  have hh := hz x (Set.Ioo_subset_Icc_self (hb hx).1)
  simp only [Set.mem_ofPred_eq, Polynomial.map_zero, eval_zero, eval_map, ← aeval_def]
  by_contra h
  exact (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h)) (hb hx).2).not_ge hh

theorem profile_positive {f : ℝ → Lp ℂ 2 stripMeasure}
    (hi : 1 < (2*π)⁻¹ * ∫ θ in (-π)..π, ‖f θ‖^2) (d : ℕ) :
    ∃ t ∈ Set.Ioo (-π) π, 0 < ‖f t‖^(2*d) := by
  by_contra! hz
  have he : (∫ t in (-π)..π, ‖f t‖^2) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_congr_fun measurableSet_Ioo (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
    intro x hx
    have h : ‖f x‖ ≤ 0 := le_of_not_gt fun h => (hz x hx).not_gt (pow_pos h _)
    change ‖f x‖^2 = 0
    rw [le_antisymm h (norm_nonneg _)]
    norm_num
  rw [he,mul_zero] at hi
  exact not_lt_of_ge zero_le_one hi


theorem profile_embedding {a ε : ℝ} {g : ℝ → ℝ} (hε : 0 < ε)
    (hc : Continuous (woldProfile a ε g))
    (hi : 1 < (2*π)⁻¹ * ∫ θ in (-π)..π, ‖woldProfile a ε g θ‖^2)
    (d : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    ∃ F : ℝ[X] →ₗ[ℝ] Lp ℂ 2 angleMeasure, Function.Injective F ∧
      ∀ p, superForm d a ε g (H*p) = ‖F p‖^2 := by
  let w := fun t => ‖woldProfile a ε g t‖^(2*d)
  have hw : Continuous w := hc.norm.pow _
  have hn : ∀ t, 0 ≤ w t := fun _ => pow_nonneg (norm_nonneg _) _
  let F := (circleMapLp (√2*ε) hw).comp (LinearMap.mulLeft ℝ H)
  have he (p) : superForm d a ε g (H*p) = ‖F p‖^2 :=
    circleForm_norm _ hw hn _
  refine ⟨F,(injective_iff_map_eq_zero _).mpr ?_,he⟩
  intro q hq
  by_contra hnq
  have hH' : H ≠ 0 := by intro h; simp [h] at hH
  have hp : 0 < superForm d a ε g (H*q) :=
    circleForm_positive (by positivity) hw hn (profile_positive hi d) (mul_ne_zero hH' hnq)
  rw [he,hq,norm_zero] at hp
  norm_num at hp


/-- Attainment and positivity use only the one-dimensional scattering result. -/
theorem profile_minimum (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞)
    (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (hg : IsUnitDensity g)
    (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hs : growthFactor (mixLaw ε (Measure.dirac a) g) < √2 * ε)
    (d k : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    0 < mixMin (superForm d a ε g) H k ∧
    ∃ q, IsMixMinimizer (superForm d a ε g) H k q ∧
      superForm d a ε g (H*q) = mixMin (superForm d a ε g) H k ∧
      ∀ u, IsMixMinimizer (superForm d a ε g) H k u → u = q := by
  have := mixLaw_prob (κ:=Measure.dirac a) hε hg
  obtain ⟨_,_,_,hc,_,_,_,hi,_⟩ :=
    supercritical_scattering a ε g p _ ha hε hg hp hgp rfl hs
  obtain ⟨F,hF,he⟩ := profile_embedding hε.1 hc hi d H hH
  exact polynomial_minimum hF he k

/-- Reduce the optimized limit and ratio to the fixed-polynomial limit of Theorem 2(2). -/
theorem collapse_of_variance (d : ℕ) [NeZero d] (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (ha : a ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure)
    (hν : ν = mixLaw ε (Measure.dirac a) g) (hsup : growthFactor ν < √2 * ε)
    (ht : ∀ P : ℝ[X], Tendsto (fun D : ℕ =>
        forestVar d ν D P / ((2 * ε ^ 2) ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * superForm d a ε g P)))
    (k : ℕ) (H : ℝ[X]) (hH : H.eval 1 = 1) :
    0 < mixMin (superForm d a ε g) H k ∧
    Tendsto (fun D : ℕ =>
        depthVar d ν D k H / ((2 * ε ^ 2) ^ D * (D : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop
      (𝓝 (dimConst d * mixMin (superForm d a ε g) H k)) ∧
    (∃ qs : ℝ[X], IsMixMinimizer (superForm d a ε g) H k qs ∧
      superForm d a ε g (H * qs) = mixMin (superForm d a ε g) H k ∧
      (∀ q, IsMixMinimizer (superForm d a ε g) H k q → q = qs) ∧
      ∀ q : ℕ → ℝ[X], (∀ D, IsMixMinimizer (forestVar d ν D) H k (q D)) →
        ∀ j : ℕ, Tendsto (fun D => (q D).coeff j) atTop (𝓝 (qs.coeff j))) ∧
    Tendsto (fun D : ℕ => depthVar d ν D k H / depthVar d ν D 0 H) atTop
      (𝓝 (mixMin (superForm d a ε g) H k / mixMin (superForm d a ε g) H 0)) ∧
    mixMin (superForm d a ε g) H k / mixMin (superForm d a ε g) H 0 ∈ Set.Ioc 0 1 := by
  obtain ⟨_,_,_,hc,_,_,_,hi,_⟩ :=
    supercritical_scattering a ε g p ν ha hε hg hp hgp hν hsup
  obtain ⟨F,hF,he⟩ := profile_embedding hε.1 hc hi d H hH
  have hν' : ν (Set.Ioo 0 1) = 1 := (prob_compl_eq_zero_iff measurableSet_Ioo).mp
    (mem_ae_iff.mp (hν.symm ▸ mixed_atom_ae ha ε g))
  let s := fun n : ℕ => (2 * ε ^ 2) ^ n * (n : ℝ) ^ (-((d : ℝ) - 1) / 2)
  have hm (j : ℕ) := forest_minimum_limit d ν hν' H hH j _ F hF he s
    (by intro n; unfold s; positivity) ht
  obtain ⟨hk,tk,hq⟩ := hm k
  obtain ⟨h₀,t₀,q₀,hq₀,he₀,_⟩ := hm 0
  refine ⟨hk,tk,hq,?_,div_pos hk h₀, (div_le_one h₀).mpr ?_⟩
  · have hd := dimConst_pos d
    have h := tk.div t₀ (mul_pos hd h₀).ne'
    rw [mul_div_mul_left _ _ hd.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have := hε.1
    exact div_div_div_cancel_right₀ (show s n ≠ 0 by unfold s; positivity) _ _
  · obtain ⟨q,hq,heq,_⟩ := hq
    rw [← heq,← he₀]
    exact hq.2 q₀ ⟨hq₀.1.1.trans (Nat.zero_le _),hq₀.1.2⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
