/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Defs

/-!
# The two helpers of the definitions, and the branch operators

This file gives evaluation lemmas for `classOf` and `clmOf`. For an s-finite measure `μ` and a
finite measure `m`, `exists_branchOp` constructs a bounded linear operator on complex `L²(μ)`
by integrating `c(x,v) h(ψ(x,v))` against `m` in `v`. It assumes measurable `c` and `ψ` and
the integral contraction bound for `m`-almost every `v`. `Operators.lean` applies this construction
to the branches of `transferOp` and `stripOp` for finite cut measures concentrated on `(0,1)`.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u v

theorem classOf_eq_toLp {X : Type u} [MeasurableSpace X] {F : Type v} [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (h : MemLp f 2 μ) : classOf μ f = h.toLp f := by
  unfold classOf
  exact dite_eq_left h

theorem coeFn_classOf {X : Type u} [MeasurableSpace X] {F : Type v} [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (h : MemLp f 2 μ) : classOf μ f =ᵐ[μ] f := by
  rw [classOf_eq_toLp h]
  exact h.coeFn_toLp

theorem clmOf_eq {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {F : E → E} (T : E →L[𝕜] E) (h : ∀ x, T x = F x) : clmOf 𝕜 F = T := by
  have hex : ∃ T : E →L[𝕜] E, ∀ x, T x = F x := ⟨T, h⟩
  unfold clmOf
  rw [dite_eq_left hex]
  ext x
  rw [hex.choose_spec x, h x]

section Branch

variable {X : Type u} {V : Type v} [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X} [SFinite μ]
  {m : Measure V} [IsFiniteMeasure m] {c : X × V → ℂ} {ψ : X × V → X}

/-- A null set of the space is met by almost no branch, because each branch contracts integrals. -/
theorem branch_ae_congr (hc : Measurable c) (hψ : Measurable ψ)
    (H : ∀ᵐ v ∂m, ∀ F : X → ℝ≥0∞, Measurable F →
      ∫⁻ x, ‖c (x, v)‖ₑ ^ 2 * F (ψ (x, v)) ∂μ ≤ ∫⁻ x, F x ∂μ)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[μ] g) :
    ∀ᵐ x ∂μ, ∀ᵐ v ∂m, c (x, v) * f (ψ (x, v)) = c (x, v) * g (ψ (x, v)) := by
  have hN : MeasurableSet {x | f x ≠ g x} := (measurableSet_eq_fun hf hg).compl
  let F : X → ℝ≥0∞ := Set.indicator {x | f x ≠ g x} 1
  have hF : Measurable F := measurable_one.indicator hN
  have hF0 : ∫⁻ x, F x ∂μ = 0 := by
    rw [lintegral_indicator_one hN]
    exact ae_iff.1 hfg
  have hm : Measurable fun p : X × V => ‖c p‖ₑ ^ 2 * F (ψ p) :=
    (hc.enorm.pow_const 2).mul (hF.comp hψ)
  have h0 : ∫⁻ x, ∫⁻ v, ‖c (x, v)‖ₑ ^ 2 * F (ψ (x, v)) ∂m ∂μ = 0 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    rw [lintegral_eq_zero_iff' (Measurable.lintegral_prod_left' hm).aemeasurable]
    filter_upwards [H] with v hv
    exact le_antisymm ((hv F hF).trans hF0.le) (zero_le)
  rw [lintegral_eq_zero_iff' (Measurable.lintegral_prod_right' hm).aemeasurable] at h0
  filter_upwards [h0] with x hx
  have hx' := (lintegral_eq_zero_iff' (hm.comp measurable_prodMk_left).aemeasurable).1 hx
  filter_upwards [hx'] with v hv
  by_cases hfgx : f (ψ (x, v)) = g (ψ (x, v))
  · rw [hfgx]
  · have : F (ψ (x, v)) = 1 := Set.indicator_of_mem (s := {x | f x ≠ g x}) hfgx 1
    have hv' : ‖c (x, v)‖ₑ ^ 2 * F (ψ (x, v)) = 0 := hv
    rw [this, mul_one] at hv'
    have : c (x, v) = 0 := by simpa using hv'
    simp [this]

theorem branch_lintegral_le (hc : Measurable c) (hψ : Measurable ψ)
    (H : ∀ᵐ v ∂m, ∀ F : X → ℝ≥0∞, Measurable F →
      ∫⁻ x, ‖c (x, v)‖ₑ ^ 2 * F (ψ (x, v)) ∂μ ≤ ∫⁻ x, F x ∂μ)
    {f : X → ℂ} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ v, ‖c (x, v) * f (ψ (x, v))‖ₑ ^ 2 ∂m ∂μ ≤ m Set.univ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have hm : Measurable fun p : X × V => ‖c p * f (ψ p)‖ₑ ^ 2 :=
    ((hc.mul (hf.comp hψ)).enorm).pow_const 2
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc ∫⁻ v, ∫⁻ x, ‖c (x, v) * f (ψ (x, v))‖ₑ ^ 2 ∂μ ∂m
      ≤ ∫⁻ _, ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ∂m := by
        refine lintegral_mono_ae ?_
        filter_upwards [H] with v hv
        simpa only [enorm_mul, mul_pow] using hv _ (hf.enorm.pow_const 2)
    _ = m Set.univ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by rw [lintegral_const, mul_comm]

theorem branch_integrable (hc : Measurable c) (hψ : Measurable ψ)
    (H : ∀ᵐ v ∂m, ∀ F : X → ℝ≥0∞, Measurable F →
      ∫⁻ x, ‖c (x, v)‖ₑ ^ 2 * F (ψ (x, v)) ∂μ ≤ ∫⁻ x, F x ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, MemLp (fun v => c (x, v) * f (ψ (x, v))) 2 m := by
  have hm : Measurable fun p : X × V => c p * f (ψ p) := hc.mul (hf.comp hψ)
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (two_ne_zero) (ENNReal.ofNat_ne_top)
      hf2.aestronglyMeasurable).1 hf2
    simpa using this
  have h1 := (branch_lintegral_le hc hψ H hf).trans_lt (ENNReal.mul_lt_top (measure_lt_top m _) hfin)
  filter_upwards [ae_lt_top (Measurable.lintegral_prod_right' (hm.enorm.pow_const 2)) h1.ne] with x hx
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (two_ne_zero) (ENNReal.ofNat_ne_top)
    (show Measurable fun v => c (x, v) * f (ψ (x, v)) from
      hm.comp measurable_prodMk_left).aestronglyMeasurable]
  simpa using hx

theorem branch_memLp (hc : Measurable c) (hψ : Measurable ψ)
    (H : ∀ᵐ v ∂m, ∀ F : X → ℝ≥0∞, Measurable F →
      ∫⁻ x, ‖c (x, v)‖ₑ ^ 2 * F (ψ (x, v)) ∂μ ≤ ∫⁻ x, F x ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    MemLp (fun x => ∫ v, c (x, v) * f (ψ (x, v)) ∂m) 2 μ ∧
      eLpNorm (fun x => ∫ v, c (x, v) * f (ψ (x, v)) ∂m) 2 μ ≤ m Set.univ * eLpNorm f 2 μ := by
  have hm : Measurable fun p : X × V => c p * f (ψ p) := hc.mul (hf.comp hψ)
  have hmeas : AEStronglyMeasurable (fun x => ∫ v, c (x, v) * f (ψ (x, v)) ∂m) μ :=
    (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hle : eLpNorm (fun x => ∫ v, c (x, v) * f (ψ (x, v)) ∂m) 2 μ ≤ m Set.univ * eLpNorm f 2 μ := by
    have key : ∫⁻ x, ‖∫ v, c (x, v) * f (ψ (x, v)) ∂m‖ₑ ^ 2 ∂μ ≤
        m Set.univ ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
      calc ∫⁻ x, ‖∫ v, c (x, v) * f (ψ (x, v)) ∂m‖ₑ ^ 2 ∂μ
          ≤ ∫⁻ x, m Set.univ * ∫⁻ v, ‖c (x, v) * f (ψ (x, v))‖ₑ ^ 2 ∂m ∂μ := by
            refine lintegral_mono fun x => ?_
            have hgx : AEMeasurable (fun v => ‖c (x, v) * f (ψ (x, v))‖ₑ) m :=
              (hm.comp measurable_prodMk_left).enorm.aemeasurable
            have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
              (aemeasurable_const (b := (1 : ℝ≥0∞))) hgx
            have h2 : (∫⁻ v, ‖c (x, v) * f (ψ (x, v))‖ₑ ∂m) ^ 2 ≤
                m Set.univ * ∫⁻ v, ‖c (x, v) * f (ψ (x, v))‖ₑ ^ 2 ∂m := by
              have h3 := pow_le_pow_left' h1 2
              simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one, mul_pow] at h3
              have h4 : ∀ y : ℝ≥0∞, (y ^ (1 / (2 : ℝ))) ^ 2 = y := fun y => by
                rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
              rw [h4, h4] at h3
              simpa using h3
            exact (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans h2
        _ = m Set.univ * ∫⁻ x, ∫⁻ v, ‖c (x, v) * f (ψ (x, v))‖ₑ ^ 2 ∂m ∂μ :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right' (hm.enorm.pow_const 2))
        _ ≤ m Set.univ * (m Set.univ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) := by
            gcongr; exact branch_lintegral_le hc hψ H hf
        _ = m Set.univ ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by rw [sq, mul_assoc]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf2.aestronglyMeasurable]
    have h5 : ∀ y : ℝ≥0∞, (y ^ 2) ^ (1 / (2 : ℝ)) = y := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have := ENNReal.rpow_le_rpow key (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h5] at this
    simpa using this
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top (measure_lt_top m _) hf2), hle⟩

theorem exists_branchOp (hc : Measurable c) (hψ : Measurable ψ)
    (H : ∀ᵐ v ∂m, ∀ F : X → ℝ≥0∞, Measurable F →
      ∫⁻ x, ‖c (x, v)‖ₑ ^ 2 * F (ψ (x, v)) ∂μ ≤ ∫⁻ x, F x ∂μ) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ h : Lp ℂ 2 μ,
      (∀ᵐ x ∂μ, Integrable (fun v => c (x, v) * h (ψ (x, v))) m) ∧
        T h =ᵐ[μ] fun x => ∫ v, c (x, v) * h (ψ (x, v)) ∂m := by
  have hmeas : ∀ h : Lp ℂ 2 μ, Measurable h := fun h => (Lp.stronglyMeasurable h).measurable
  have hint : ∀ h : Lp ℂ 2 μ, ∀ᵐ x ∂μ, Integrable (fun v => c (x, v) * h (ψ (x, v))) m := fun h =>
    (branch_integrable hc hψ H (hmeas h) (Lp.memLp h)).mono fun x hx => hx.integrable one_le_two
  let hL := fun h : Lp ℂ 2 μ => (branch_memLp hc hψ H (hmeas h) (Lp.memLp h)).1
  let T₀ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun h => (hL h).toLp _
      map_add' := fun h h' => by
        apply Lp.ext
        refine (hL (h + h')).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        filter_upwards [(hL h).coeFn_toLp, (hL h').coeFn_toLp, hint h, hint h',
          branch_ae_congr hc hψ H (hmeas (h + h')) ((hmeas h).add (hmeas h')) (Lp.coeFn_add h h')]
          with x h1 h2 h3 h4 h5
        rw [Pi.add_apply, h1, h2, ← integral_add h3 h4]
        refine integral_congr_ae (h5.mono fun v hv => ?_)
        simpa [mul_add] using hv
      map_smul' := fun a h => by
        apply Lp.ext
        refine (hL (a • h)).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
        filter_upwards [(hL h).coeFn_toLp,
          branch_ae_congr hc hψ H (hmeas (a • h)) ((hmeas h).const_smul a) (Lp.coeFn_smul a h)]
          with x h1 h5
        rw [Pi.smul_apply, RingHom.id_apply, h1, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (h5.mono fun v hv => ?_)
        simp only [Pi.smul_apply, smul_eq_mul] at hv
        simp only
        rw [hv]; ring }
  refine ⟨T₀.mkContinuous (m Set.univ).toReal fun h => ?_, fun h => ⟨hint h, (hL h).coeFn_toLp⟩⟩
  change ‖(hL h).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top m _) (Lp.eLpNorm_ne_top h))
    (branch_memLp hc hψ H (hmeas h) (Lp.memLp h)).2

end Branch

end SpectralPhaseTransitionGeneralizedHermiteLaw
