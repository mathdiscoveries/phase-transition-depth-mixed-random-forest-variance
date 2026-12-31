/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CentralEnergy
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CompactTest

/-!
# Compactness of the bounded-density part away from the input endpoints
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {m : Measure ℝ} [IsFiniteMeasure m] {M c x : ℝ}

theorem central_integrable (hm : m ≤ ENNReal.ofReal M • unitMeasure)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (t : ℝ) (h : Lp ℂ 2 unitMeasure) :
    Integrable (centralBranch c t x h) m := by
  suffices MemLp (centralBranch c t x h) 2 m from this.integrable one_le_two
  have hf := (Lp.stronglyMeasurable h).measurable
  have he := central_energy hm hx hc t h hf
  rw [lintegral_norm_sq] at he
  rw [memLp_iff,eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (central_measurable c t x hf).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact he.trans_lt (by finiteness)

theorem central_bound (hm : m ≤ ENNReal.ofReal M • unitMeasure)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (t : ℝ) (h : Lp ℂ 2 unitMeasure) :
    ‖∫ v, centralBranch c t x h v ∂m‖ ≤
      √(m.real Set.univ * (ENNReal.ofReal M * (2 * ENNReal.ofReal c⁻¹)).toReal) * ‖h‖ := by
  have hf := (Lp.stronglyMeasurable h).measurable
  have he := central_energy hm hx hc t h hf
  rw [lintegral_norm_sq] at he
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
    (aemeasurable_const (b := (1 : ℝ≥0∞))) (central_measurable c t x hf).enorm.aemeasurable
  have h₃ := pow_le_pow_left' h₁ 2
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one, mul_pow] at h₃
  have h₄ : ∀ y : ℝ≥0∞, (y ^ (1 / (2 : ℝ))) ^ 2 = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [h₄,h₄] at h₃
  simp only [ENNReal.rpow_two] at h₃
  have h₅ := (pow_le_pow_left' (enorm_integral_le_lintegral_enorm
    (μ := m) (centralBranch c t x h)) 2).trans (h₃.trans (mul_le_mul_right he _))
  have h₆ := ENNReal.toReal_mono (by finiteness) h₅
  rw [ENNReal.toReal_pow,toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_pow,toReal_enorm,← mul_assoc] at h₆
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact h₆

theorem central_functional (hm : m ≤ ENNReal.ofReal M • unitMeasure)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (t : ℝ) :
    ∃ L : Lp ℂ 2 unitMeasure →L[ℂ] ℂ,
      ∀ h : Lp ℂ 2 unitMeasure, L h = ∫ v, centralBranch c t x h v ∂m := by
  have hf (h : Lp ℂ 2 unitMeasure) := (Lp.stronglyMeasurable h).measurable
  let L : Lp ℂ 2 unitMeasure →ₗ[ℂ] ℂ :=
    { toFun := fun h => ∫ v, centralBranch c t x h v ∂m
      map_add' := by
        intro h g
        rw [integral_congr_ae (central_congr hm hx hc t (hf _) ((hf h).add (hf g)) (Lp.coeFn_add h g)),
          ← integral_add (central_integrable hm hx hc t h) (central_integrable hm hx hc t g)]
        apply integral_congr_ae
        filter_upwards with v
        unfold centralBranch branchValue Set.indicator
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := by
        intro a h
        rw [integral_congr_ae (central_congr hm hx hc t (hf _)
          (measurable_const.smul (hf h)) (Lp.coeFn_smul a h)), ← integral_smul]
        apply integral_congr_ae
        filter_upwards with v
        unfold centralBranch branchValue Set.indicator
        simp only [Pi.mul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }
  exact ⟨L.mkContinuous _ (central_bound hm hx hc t),fun _ => rfl⟩

theorem central_compact (hm : m ≤ ENNReal.ofReal M • unitMeasure)
    (hs : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (t : ℝ) :
    IsCompactOperator (transferOp t m * (1 - corners c) : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure) := by
  have hu (x : ℝ) : ∃ L : Lp ℂ 2 unitMeasure →L[ℂ] ℂ, x ∈ Set.Ioo (0:ℝ) 1 →
      ∀ h : Lp ℂ 2 unitMeasure, L h = ∫ v, centralBranch c t x h v ∂m := by
    by_cases hx : x ∈ Set.Ioo (0:ℝ) 1
    · obtain ⟨L,hL⟩ := central_functional hm hx hc t
      exact ⟨L,fun _ => hL⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose L hL using hu
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  refine compact_of_evaluations _ L _ (ae_unit_mem.mono fun x hx h =>
    (congrArg norm (hL x hx h)).le.trans (central_bound hm hx hc t h)) ?_
  intro h
  let w := (1 - corners c) h
  have he : w =ᵐ[unitMeasure] (Set.Icc c (1-c)).indicator h := by
    change (h - corners c h : Lp ℂ 2 unitMeasure) =ᵐ[unitMeasure] _
    filter_upwards [Lp.coeFn_sub h (corners c h), corners_rep c h] with y hy hz
    rw [hy, Pi.sub_apply,hz]
    by_cases hh : y ∈ Set.Icc c (1-c) <;> simp [hh]
  have hmc : m (Set.Ioo 0 1)ᶜ = 0 := ae_iff.mp hs
  have hc' := branchValue_congr hmc t (Lp.stronglyMeasurable w).measurable
    ((Lp.stronglyMeasurable h).measurable.indicator measurableSet_Icc) he
  refine (transferOp_spec hmc t w).2.trans ?_
  filter_upwards [hc',ae_unit_mem] with x hx hx'
  rw [hL x hx']
  exact integral_congr_ae hx

end SpectralPhaseTransitionGeneralizedHermiteLaw
