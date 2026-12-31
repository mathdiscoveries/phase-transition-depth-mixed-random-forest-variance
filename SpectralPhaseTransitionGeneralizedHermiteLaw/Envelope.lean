/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.SectionTransfer
public import SpectralPhaseTransitionGeneralizedHermiteLaw.EnergyGain

/-!
# A scalar envelope for the vertical norms at every depth
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Starting from the constant one, keep the powers unnormalized. -/
noncomputable def envelope (ν : Measure ℝ) (n : ℕ) : Lp ℂ 2 unitMeasure :=
  (transferOp 0 ν ^ n) (classOf unitMeasure (fun _ => (1:ℂ)))

omit [IsProbabilityMeasure ν] in
theorem envelope_zero :
    envelope ν 0 =ᵐ[unitMeasure] fun _ => (1:ℂ) := by
  rw [envelope,pow_zero,one_apply_eq_self]
  exact coeFn_classOf (memLp_const _)

theorem envelope_succ (ν : Measure ℝ) (n : ℕ) :
    envelope ν (n+1) = transferOp 0 ν (envelope ν n) := by
  rw [envelope,pow_succ',mul_apply_eq_comp]
  rfl

theorem envelope_mass (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∫ x, (envelope ν n x).re ∂unitMeasure = growthFactor ν ^ n := by
  have he : ∫ x, envelope ν n x ∂unitMeasure = (growthFactor ν : ℂ)^n := by
    induction n with
    | zero => rw [integral_congr_ae envelope_zero,integral_const,probReal_univ,one_smul,pow_zero]
    | succ n ih => rw [envelope_succ,transfer_mass hν,ih,pow_succ']
  have h := integral_re (𝕜:=ℂ) ((Lp.memLp (envelope ν n)).integrable one_le_two)
  rw [he,← Complex.ofReal_pow] at h
  exact h

theorem envelope_pos (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∀ᵐ x ∂unitMeasure, ‖envelope ν n x‖ ≤ (envelope ν n x).re := by
  induction n with
  | zero =>
    filter_upwards [envelope_zero (ν:=ν)] with x hx
    simp [hx]
  | succ n ih =>
    rw [envelope_succ]
    exact transfer_domination le_rfl (ae_iff.mp hν) 0 ih

theorem seed_section : ∀ᵐ x ∂unitMeasure, verticalSq gapSeed x ≤ 2 := by
  have hg := coeFn_gapSeed
  unfold stripMeasure at hg
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with x hx
  calc
    _ ≤ ∫⁻ s, (Set.Ioi (0:ℝ)).indicator (fun s => ENNReal.ofReal (2 * Real.exp (-s))) s := by
      apply lintegral_mono_ae
      filter_upwards [hx] with s hs
      erw [hs,seedFun]
      split_ifs with h
      · apply le_of_eq
        rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0:ℝ) from h.1),← ofReal_norm,
          Complex.norm_real,Real.norm_of_nonneg (by positivity),ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),
          ENNReal.ofReal_ofNat]
        exact gapWeight_sq s
      · simp
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioi,← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_neg_Ioi _).const_mul 2) (Eventually.of_forall fun s => by positivity),
        integral_const_mul,integral_exp_neg_Ioi]
      simp

theorem envelope_section (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    SectionBound ((stripOp ν ^ n) gapSeed) ((√2:ℂ) • envelope ν n) := by
  induction n with
  | zero =>
    rw [pow_zero,one_apply_eq_self]
    filter_upwards [seed_section,envelope_zero (ν:=ν),Lp.coeFn_smul (√2:ℂ) (envelope ν 0)]
      with x hx he hs
    rw [hs,Pi.smul_apply,he,smul_eq_mul,mul_one,Complex.ofReal_re,
      ← ENNReal.ofReal_pow (by positivity),Real.sq_sqrt (by norm_num),ENNReal.ofReal_ofNat]
    exact ⟨by positivity,hx⟩
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,envelope_succ,← map_smul]
    exact ih.step hν

end SpectralPhaseTransitionGeneralizedHermiteLaw
