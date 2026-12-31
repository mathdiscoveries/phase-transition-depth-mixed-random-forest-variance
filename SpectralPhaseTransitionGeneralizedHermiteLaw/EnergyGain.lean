/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.OneAxis
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Threshold

/-!
# Strict growth of the normalized energy at the first split
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {a ε : ℝ} {g : ℝ → ℝ}

theorem mixed_atom_ae (ha : a ∈ Set.Ioo (0:ℝ) 1) (ε : ℝ) (g : ℝ → ℝ) :
    ∀ᵐ v ∂mixLaw ε (Measure.dirac a) g, v ∈ Set.Ioo (0:ℝ) 1 := by
  rw [ae_iff,mixLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    ae_iff.mp (densityLaw_ae g)]
  simp [ha.1,ha.2]

theorem pairDepth_mass (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∫⁻ z, pairDepth ν n z ∂unitMeasure.prod unitMeasure = 1 := by
  induction n with
  | zero => simp [pairDepth]
  | succ n ih =>
    have hm := measurable_pairDepth ν n
    rw [pairDepth,lintegral_lintegral_swap (measurable_pairStep hm).aemeasurable]
    rw [lintegral_congr_ae (hν.mono fun v hv => (pairStep_mass hv hm).trans ih)]
    simp

theorem pairOverlap_self (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    pairOverlap ν n n = ENNReal.ofReal (‖((stripOp ν)^n) gapSeed‖^2) := by
  rw [← (strip_overlap hν n n).2,inner_self_eq_norm_sq_to_K,← ofReal_norm]
  simp

theorem pairOverlap_lb (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    1 ≤ pairOverlap ν n n := by
  have he := (strip_overlap hν 0 n).2
  simp only [pairOverlap,pairDepth.eq_1,one_mul,pairDepth_mass hν,pow_zero,
    one_apply_eq_self,← ofReal_norm] at he
  have h := norm_inner_le_norm (𝕜:=ℂ) gapSeed (((stripOp ν)^n) gapSeed)
  rw [norm_gapSeed,one_mul] at h
  have ht := (ENNReal.ofReal_le_ofReal h)
  rw [he] at ht
  rw [pairOverlap_self hν,ENNReal.ofReal_pow (norm_nonneg _)]
  exact one_le_pow₀ ht

theorem mixed_depth (he : ν = mixLaw ε (Measure.dirac a) g) (n : ℕ) (z : ℝ × ℝ) :
    pairDepth ν (n+1) z = ENNReal.ofReal ε * pairStep (pairDepth ν n) z a +
      ENNReal.ofReal (1-ε) * (∫⁻ v, pairStep (pairDepth ν n) z v ∂densityLaw g) := by
  subst ν
  simp only [pairDepth,mixLaw,lintegral_add_measure,lintegral_smul_measure,
    lintegral_dirac,smul_eq_mul]

/-- Dropping the cross term also retains the square of the continuous contribution. -/
theorem energy_step (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : IsUnitDensity g)
    (he : ν = mixLaw ε (Measure.dirac a) g) (n : ℕ) :
    ENNReal.ofReal ε ^ 2 * (2 * pairOverlap ν n n) +
      ENNReal.ofReal (1-ε) ^ 2 *
        (∫⁻ z, (∫⁻ v, pairStep (pairDepth ν n) z v ∂densityLaw g)^2 ∂unitMeasure.prod unitMeasure)
      ≤ pairOverlap ν (n+1) (n+1) := by
  have := densityLaw_prob hg
  have hm := measurable_pairDepth ν n
  have hb : Measurable fun z => pairStep (pairDepth ν n) z a :=
    (measurable_pairStep hm).comp measurable_prodMk_right
  unfold pairOverlap
  rw [← pairStep_inner ha hm hm,← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_const_mul' _ _ (by finiteness),← lintegral_add_left (f:=fun z =>
      ENNReal.ofReal ε ^ 2 * (pairStep (pairDepth ν n) z a * pairStep (pairDepth ν n) z a))
      (Measurable.const_mul (hb.mul hb) _)]
  apply lintegral_mono
  intro z
  dsimp only
  rw [mixed_depth he,← sq (pairStep _ _ _),← sq (_+_),← mul_pow,← mul_pow,add_sq,add_assoc]
  gcongr
  exact le_add_self

theorem energy_gain (ha : a ∈ Set.Ioo (0:ℝ) 1) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hg : IsUnitDensity g) (he : ν = mixLaw ε (Measure.dirac a) g) :
    ∀ n : ℕ, 1 + (1-ε)^2 / (2*ε^2) ≤
      (hsNormSq (forestOp 1 ν (n+1))).toReal / (2*ε^2)^(n+1) := by
  have := densityLaw_prob hg
  have hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1 := he.symm ▸ mixed_atom_ae ha ε g
  have hε' := hε.1
  have hr := sub_pos.mpr hε.2
  let c := ENNReal.ofReal (2*ε^2)
  have hc : c = 2 * ENNReal.ofReal ε ^ 2 := by
    unfold c
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow hε'.le,
      ENNReal.ofReal_ofNat]
  have hb (n : ℕ) : (c + ENNReal.ofReal (1-ε)^2) * c^n ≤ pairOverlap ν (n+1) (n+1) := by
    induction n with
    | zero =>
      refine le_trans ?_ (energy_step ha hg he 0)
      rw [pow_zero,mul_one,hc,pairOverlap]
      simp only [pairDepth.eq_1,lintegral_const,measure_univ,mul_one]
      rw [mul_comm (2:ℝ≥0∞)]
      refine add_le_add le_rfl (le_mul_of_one_le_right' ?_)
      simpa only [pairOverlap,pairDepth,sq] using pairOverlap_lb (densityLaw_ae g) 1
    | succ n ih =>
      refine le_trans ?_ ((le_self_add).trans (energy_step ha hg he (n+1)))
      rw [pow_succ c n,← mul_assoc]
      refine (mul_le_mul_left ih c).trans_eq ?_
      rw [hc]
      ac_rfl
  intro n
  have h := hb n
  unfold c at h
  rw [pairOverlap_self hν,← ENNReal.ofReal_pow hr.le,← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [forest_one_norm hν,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  rw [pow_succ (2*ε^2) n]
  field_simp

end SpectralPhaseTransitionGeneralizedHermiteLaw
