/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldOrbit
public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldParseval

/-!
# Polarization of the Wold energy identity
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

local notation "Strip" => Lp ℂ 2 stripMeasure
local notation "π" => Real.pi
variable {a : ℝ} {h u : Strip}

theorem angle_integrable {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hc : Continuous f) : Integrable f angleMeasure :=
  (hc.integrableOn_Icc (μ:=volume) (a:=-π) (b:=π)).mono_set Set.Ioc_subset_Icc_self

theorem wold_inner_re (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hh : Summable fun r => ‖woldCoeff a r h‖)
    (hu : Summable fun r => ‖woldCoeff a r u‖) :
    RCLike.re (∫ θ, inner ℂ (woldSum a h θ) (woldSum a u θ) ∂angleMeasure) =
      2*π * RCLike.re (inner ℂ h u) := by
  have hc := woldSum_continuous hh
  have hd := woldSum_continuous hu
  obtain ⟨hs,he⟩ := wold_add hh hu
  rw [← integral_re (angle_integrable (hc.inner hd))]
  simp_rw [re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← sq,← he]
  have hi : Integrable (fun θ => ‖woldSum a (h+u) θ‖^2) angleMeasure := angle_integrable ((woldSum_continuous hs).norm.pow 2)
  have hj : Integrable (fun θ => ‖woldSum a h θ‖^2) angleMeasure := angle_integrable (hc.norm.pow 2)
  have hk : Integrable (fun θ => ‖woldSum a u θ‖^2) angleMeasure := angle_integrable (hd.norm.pow 2)
  have hl : Integrable (fun θ => ‖woldSum a (h+u) θ‖^2 - ‖woldSum a h θ‖^2) angleMeasure := hi.sub hj
  rw [integral_div,integral_sub hl hk,
    integral_sub hi hj,wold_parseval ha ha' hs,wold_parseval ha ha' hh,
    wold_parseval ha ha' hu]
  ring

theorem wold_inner (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hh : Summable fun r => ‖woldCoeff a r h‖)
    (hu : Summable fun r => ‖woldCoeff a r u‖) :
    (∫ θ, inner ℂ (woldSum a h θ) (woldSum a u θ) ∂angleMeasure) =
      ((2*π:ℝ):ℂ) * inner ℂ h u := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    exact wold_inner_re ha ha' hh hu
  have he (r) : woldCoeff a r (Complex.I • u) = Complex.I • woldCoeff a r u := by
    simp only [woldCoeff,map_smul]
  have hs : Summable fun r => ‖woldCoeff a r (Complex.I • u)‖ := by
    simpa only [he,norm_smul,Complex.norm_I,one_mul] using hu
  have hI (θ) : woldSum a (Complex.I • u) θ = Complex.I • woldSum a u θ := by
    rw [show woldSum a u θ = ∑' r, wave r θ • woldCoeff a r u from rfl,
      ← (wave_summable hu θ).tsum_const_smul]
    exact tsum_congr (fun i => by rw [he,smul_comm,wave])
  have hi := wold_inner_re ha ha' hh hs
  simp_rw [hI,inner_smul_right,integral_const_mul] at hi
  rw [Complex.im_ofReal_mul]
  have hre (z : ℂ) : RCLike.re z = z.re := rfl
  simpa only [hre,Complex.I_mul_re,mul_neg,neg_inj] using hi

end SpectralPhaseTransitionGeneralizedHermiteLaw
