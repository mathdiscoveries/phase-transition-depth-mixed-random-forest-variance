/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.SpectralLower

/-!
# Bounded density truncations of the absolutely continuous part
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {m ν : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure ν]

theorem transfer_add (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1)
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    transferOp t (m+ν) = transferOp t m + transferOp t ν := by
  have ha : ∀ᵐ v ∂m+ν, v ∈ Set.Ioo (0:ℝ) 1 := ae_add_measure_iff.mpr ⟨hm,hν⟩
  apply ContinuousLinearMap.ext
  intro h
  apply Lp.ext
  obtain ⟨hm₁,hm₂⟩ := transferOp_spec (m := m) (ae_iff.mp hm) t h
  obtain ⟨hn₁,hn₂⟩ := transferOp_spec (m := ν) (ae_iff.mp hν) t h
  refine (transferOp_spec (m := m+ν) (ae_iff.mp ha) t h).2.trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add (transferOp t m h) (transferOp t ν h)).symm
  filter_upwards [hm₁,hm₂,hn₁,hn₂] with x hx hy hz hw
  rw [Pi.add_apply,hy,hw,integral_add_measure hx hz]

omit [IsFiniteMeasure ν] in
/-- Restricting the density to a bounded level set makes the affine smoothing estimate applicable. -/
theorem cutoff_domination (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    (volume.withDensity (ν.rnDeriv volume)).restrict {x | ν.rnDeriv volume x ≤ n} ≤
      ENNReal.ofReal (n:ℝ) • unitMeasure := by
  let f := ν.rnDeriv volume
  let S := {x | f x ≤ n}
  let I := Set.Ioo (0:ℝ) 1
  have hm : MeasurableSet S := measurableSet_le (ν.measurable_rnDeriv volume) measurable_const
  have ha : ∀ᵐ v ∂(volume.withDensity f).restrict S, v ∈ I :=
    ae_restrict_of_ae (hν.filter_mono (ae_mono (ν.withDensity_rnDeriv_le volume)))
  apply Measure.le_intro
  intro s hs _
  change (volume.withDensity f).restrict S s ≤ _
  rw [← Measure.restrict_eq_self_of_ae_mem ha, Measure.restrict_apply hs,
    Measure.restrict_apply (hs.inter measurableSet_Ioo),
    withDensity_apply _ ((hs.inter measurableSet_Ioo).inter hm),
    Measure.smul_apply,smul_eq_mul,unitMeasure,Measure.restrict_apply hs,ENNReal.ofReal_natCast]
  calc
    _ ≤ ∫⁻ _x in (s ∩ I) ∩ S, (n:ℝ≥0∞) :=
      lintegral_mono_ae ((ae_restrict_mem ((hs.inter measurableSet_Ioo).inter hm)).mono
        fun _ hx => hx.2)
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_mul_right (measure_mono Set.inter_subset_left) _

theorem cutoff_tail (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun n : ℕ =>
      (volume.withDensity (ν.rnDeriv volume)) {x | ν.rnDeriv volume x ≤ n}ᶜ) atTop (𝓝 0) := by
  let f := ν.rnDeriv volume
  let S := fun n : ℕ => {x | f x ≤ n}ᶜ
  have hm (n) : MeasurableSet (S n) :=
    (measurableSet_le (ν.measurable_rnDeriv volume) measurable_const).compl
  have ha : Antitone S := fun i j hij => Set.compl_subset_compl.mpr
    (fun _ hx => le_trans hx (Nat.cast_le.mpr hij : (i : ℝ≥0∞) ≤ j))
  have hz : volume.withDensity f (⋂ n, S n) = 0 := by
    apply withDensity_absolutelyContinuous
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ν.rnDeriv_lt_top volume] with x hx
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hx.ne
    exact fun he => (Set.mem_iInter.mp he n) hn.le
  rw [← hz]
  exact tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) ha
    ⟨0,measure_ne_top _ _⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw
