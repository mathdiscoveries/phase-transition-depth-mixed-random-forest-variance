/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PhaseStrict
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Moments
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# The transfer multiplier as a characteristic function of the tilted log length
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Use log length so the sign agrees with the transfer phase. -/
noncomputable def logLengthLaw (ν : Measure ℝ) :=
  (tiltedLaw ν).map (fun p => Real.log p.2)

theorem logLength_moments (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    MemLp id n (logLengthLaw ν) := by
  rw [logLengthLaw,memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  rcases n.eq_zero_or_pos with h|h
  · subst n
    simp only [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr (Measurable.aestronglyMeasurable (by fun_prop))
  rw [memLp_iff,eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by exact_mod_cast h.ne') (by simp) (Measurable.aestronglyMeasurable (by fun_prop))]
  simpa using log_moment_finite hν h

theorem child_phase_exp {v : ℝ} (hv : 0 < v) (t : ℝ) :
    childPhase t v = (√v:ℂ) * Complex.exp (t * (Real.log v : ℂ) * Complex.I) := by
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hh := half_power hv
  rw [Complex.ofReal_zero,mul_zero,add_zero] at hh
  rw [childPhase,Complex.cpow_add _ _ hv',← mul_assoc,hh,Complex.cpow_def_of_ne_zero hv',
    Complex.ofReal_log hv.le]
  congr 2
  ring

theorem massFactor_charFun (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    charFun (logLengthLaw ν) t = (growthFactor ν : ℂ)⁻¹ * massFactor ν t := by
  have := isProbabilityMeasure_tiltedLaw hν
  let F (p : ℝ × ℝ) := Complex.exp (t * (Real.log p.2 : ℂ) * Complex.I)
  have hm : Measurable F := by unfold F; fun_prop
  have hb (p) : ‖F p‖ ≤ 1 := by simp [F,Complex.norm_exp]
  have hi : Integrable F (tiltedLaw ν) := Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall hb)
  rw [charFun_apply_real,logLengthLaw,integral_map (by fun_prop) (by fun_prop)]
  change (∫ p, F p ∂tiltedLaw ν) = _
  rw [← Complex.ofReal_inv,massFactor]
  apply Complex.ext
  · have aux {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hf : Integrable f μ) :
        (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ := (integral_re hf).symm
    rw [aux hi,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,aux (childPhase_integrable hν t)]
    rw [tilted_expectation hν (fun p => (F p).re) (Complex.continuous_re.measurable.comp hm) ⟨1,fun p => (Complex.abs_re_le_norm _).trans (hb p)⟩]
    congr 1
    apply integral_congr_ae
    filter_upwards [hν] with v hv
    simp [child_phase_exp hv.1,child_phase_exp (sub_pos.mpr hv.2),F]
  · have aux {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hf : Integrable f μ) :
        (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ := (integral_im hf).symm
    rw [aux hi,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,aux (childPhase_integrable hν t)]
    rw [tilted_expectation hν (fun p => (F p).im) (Complex.continuous_im.measurable.comp hm) ⟨1,fun p => (Complex.abs_im_le_norm _).trans (hb p)⟩]
    congr 1
    apply integral_congr_ae
    filter_upwards [hν] with v hv
    simp [child_phase_exp hv.1,child_phase_exp (sub_pos.mpr hv.2),F]

theorem smooth_logLength (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (charFun (logLengthLaw ν)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ =>
      (d : ℂ)⁻¹ * ∑ i : Fin d, charFun (logLengthLaw ν) (x i)) := by
  have := isProbabilityMeasure_tiltedLaw hν
  have : IsFiniteMeasure (logLengthLaw ν) := by unfold logLengthLaw; infer_instance
  have h : ContDiff ℝ (⊤ : ℕ∞) (charFun (logLengthLaw ν)) :=
    contDiff_charFun' (logLength_moments hν)
  exact ⟨h,contDiff_const.mul (ContDiff.sum fun i _ => h.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i))⟩



/-- Second-order expansion used before averaging over coordinates. -/
theorem logLength_taylor (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    (fun t : ℝ => charFun (logLengthLaw ν) t -
      (1 - (meanLog ν : ℂ) * t * Complex.I -
        ((varLog ν + meanLog ν ^ 2 : ℝ) : ℂ) * (t:ℂ) ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 := by
  have := isProbabilityMeasure_tiltedLaw hν
  have : IsFiniteMeasure (logLengthLaw ν) := by unfold logLengthLaw; infer_instance
  let L : ℝ × ℝ → ℝ := fun p => Real.log p.2
  have hm : AEMeasurable L (tiltedLaw ν) := by unfold L; fun_prop
  have hi : MemLp id 2 (logLengthLaw ν) := by simpa using logLength_moments hν 2
  have h₁ : ∫ p, L p ∂tiltedLaw ν = -meanLog ν := by rw [meanLog,integral_neg,neg_neg]
  have h₂ : ∫ p, (L ^ 2) p ∂tiltedLaw ν = varLog ν + meanLog ν ^ 2 := by
    rw [varLog,variance_eq_sub (memLp_log hν),meanLog,sub_add_cancel]
    simp [L]
  have he (t : ℝ) := taylorWithinEval_charFun_two_zero hm hi t
  simp only [h₁,h₂,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at he
  change (fun t : ℝ => charFun ((tiltedLaw ν).map L) t - _) =o[𝓝 0] _
  simp_rw [← he]
  convert! taylor_isLittleO_univ (contDiff_charFun (n := 2) hi) using 1
  simp


end SpectralPhaseTransitionGeneralizedHermiteLaw
