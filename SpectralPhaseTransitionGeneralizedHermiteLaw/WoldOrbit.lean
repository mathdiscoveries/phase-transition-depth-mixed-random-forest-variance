/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldSeries
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Scattering

/-!
# The shifted Wold transform along the normalized orbit
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate
local notation "Strip" => Lp ℂ 2 stripMeasure
variable {a ε : ℝ} {g : ℝ → ℝ} {h u : Strip}

theorem wold_add (hh : Summable fun r => ‖woldCoeff a r h‖)
    (hu : Summable fun r => ‖woldCoeff a r u‖) :
    (Summable fun r => ‖woldCoeff a r (h+u)‖) ∧
    ∀ θ, woldSum a (h+u) θ = woldSum a h θ + woldSum a u θ := by
  have he (r : ℕ) : woldCoeff a r (h+u) = woldCoeff a r h + woldCoeff a r u := by
    simp only [woldCoeff,map_add]
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) (hh.add hu),?_⟩
  · rw [he]; exact norm_add_le _ _
  intro θ
  simp only [woldSum,he,smul_add]
  exact (wave_summable hh θ).tsum_add (wave_summable hu θ)

theorem wold_shift (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hh : Summable fun r => ‖woldCoeff a r h‖) :
    (Summable fun r => ‖woldCoeff a r (shiftV a h)‖) ∧
    ∀ θ, woldSum a (shiftV a h) θ = wave 1 θ • woldSum a h θ := by
  have hv := (shift_is_pure a ha ha').1
  have he (r : ℕ) : woldCoeff a (r+1) (shiftV a h) = woldCoeff a r h := by
    rw [woldCoeff,pow_succ,mul_apply_eq_comp,show (shiftV a).adjoint (shiftV a h) = h from DFunLike.congr_fun hv h]
    rfl
  have hz : woldCoeff a 0 (shiftV a h) = 0 := by
    rw [woldCoeff,pow_zero,one_apply_eq_self,← mul_apply_eq_comp,sub_mul,
      one_mul,mul_assoc,hv,mul_one,sub_self,zero_apply]
  have hs : Summable fun r => ‖woldCoeff a r (shiftV a h)‖ := by
    rw [← summable_nat_add_iff 1]
    simpa only [he] using hh
  refine ⟨hs,fun θ => ?_⟩
  rw [show woldSum a (shiftV a h) θ = _ from (wave_summable hs θ).tsum_eq_zero_add,
    hz,smul_zero,zero_add,show woldSum a h θ = ∑' r, wave r θ • woldCoeff a r h from rfl,← (wave_summable hh θ).tsum_const_smul]
  apply tsum_congr
  intro r
  rw [he,wave_pow,wave_pow,pow_one,pow_succ',mul_smul,wave_pow r]

theorem wave_cancel (n : ℕ) (θ : ℝ) :
    wave (n+1) (-θ) * wave 1 θ = wave n (-θ) := by
  rw [wave_pow,wave_pow,wave_pow,pow_one,pow_succ,mul_assoc,← Complex.exp_add]
  simp


theorem wold_orbit (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hg : IsUnitDensity g)
    (hh : Summable fun r => ‖woldCoeff a r gapSeed‖)
    (hf : Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (scatterTerm a ε g i.1)‖))
    (n : ℕ) :
    (Summable fun r => ‖woldCoeff a r (orbit (mixLaw ε (Measure.dirac a) g) ε n)‖) ∧
    ∀ θ, wave n (-θ) • woldSum a (orbit (mixLaw ε (Measure.dirac a) g) ε n) θ =
      woldSum a gapSeed θ + ∑ i ∈ Finset.range n, response a (scatterTerm a ε g) i θ := by
  induction n with
  | zero => simpa [orbit,wave_pow] using hh
  | succ n ih =>
    have hv := wold_shift ha ha' ih.1
    have hu : Summable fun r => ‖woldCoeff a r (scatterTerm a ε g n)‖ := hf.prod_factor n
    have hw := wold_add hv.1 hu
    rw [orbit_step ha hε hg]
    refine ⟨hw.1,fun θ => ?_⟩
    rw [hw.2,hv.2,smul_add,smul_smul,wave_cancel,ih.2,Finset.sum_range_succ,← add_assoc]
    rfl

end SpectralPhaseTransitionGeneralizedHermiteLaw
