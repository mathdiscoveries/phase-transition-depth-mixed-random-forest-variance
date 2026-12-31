/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Threshold

/-!
# Quantitative truncation of an Lp split density
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {g : ℝ → ℝ} {p : ℝ≥0∞}

theorem density_moment (hp : 1 < p) (hgp : MemLp g p unitMeasure) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun x => ‖g x‖ ^ (t+1)) unitMeasure := by
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  have hq' : 1 < q.toReal := by
    simpa using ENNReal.toReal_strict_mono (hqp.trans_le le_top).ne hq
  refine ⟨q.toReal-1,sub_pos.mpr hq',?_⟩
  simpa using (hgp.mono_exponent hqp.le).integrable_norm_rpow'

theorem density_tail (hg : IsUnitDensity g) (hp : 1 < p) (hgp : MemLp g p unitMeasure) :
    ∃ t C : ℝ, 0 < t ∧ 0 ≤ C ∧ ∀ M : ℝ, 0 < M →
      ∃ S : Set ℝ, MeasurableSet S ∧ (densityLaw g).restrict S ≤ ENNReal.ofReal M • unitMeasure ∧
        ((densityLaw g).restrict Sᶜ Set.univ).toReal ≤ C * M^(-t) := by
  obtain ⟨t,ht,hi⟩ := density_moment hp hgp
  refine ⟨t,∫ x, ‖g x‖^(t+1) ∂unitMeasure,ht,integral_nonneg (fun _ => by positivity),fun M hM => ?_⟩
  let f := hg.1.aestronglyMeasurable.mk g
  have hf : Measurable f := hg.1.aestronglyMeasurable.measurable_mk
  have he : g =ᵐ[unitMeasure] f := hg.1.aestronglyMeasurable.ae_eq_mk
  let S := {x | f x ≤ M}
  have hs : MeasurableSet S := measurableSet_le hf measurable_const
  refine ⟨S,hs,?_,?_⟩
  · apply Measure.le_intro
    intro s hsm _
    rw [Measure.restrict_apply hsm,densityLaw,withDensity_apply _ (hsm.inter hs),
      Measure.smul_apply,smul_eq_mul]
    refine le_trans ?_ (mul_le_mul_right (measure_mono (Set.inter_subset_left (s:=s) (t:=S))) _)
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hsm.inter hs),ae_restrict_of_ae he] with x hx he
    exact ENNReal.ofReal_le_ofReal (he.le.trans hx.2)
  · rw [Measure.restrict_apply_univ,densityLaw,withDensity_apply _ hs.compl,
      ← ofReal_integral_eq_lintegral_ofReal hg.1.integrableOn (ae_restrict_of_ae hg.2.1),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hg.2.1)),
      ← integral_mul_const]
    refine (integral_mono_ae hg.1.integrableOn (hi.mul_const (M^(-t))).integrableOn ?_).trans
      (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => by positivity)
        (hi.mul_const _))
    filter_upwards [ae_restrict_mem hs.compl,ae_restrict_of_ae he,
      ae_restrict_of_ae hg.2.1] with x hx he hx'
    have hl : M ≤ g x := (not_le.mp (show ¬ f x ≤ M from hx)).le.trans_eq he.symm
    have hg' := hM.trans_le hl
    dsimp
    rw [abs_of_nonneg hx',Real.rpow_add_one hg'.ne',Real.rpow_neg hM.le,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM.le hl ht.le) hx'

end SpectralPhaseTransitionGeneralizedHermiteLaw
