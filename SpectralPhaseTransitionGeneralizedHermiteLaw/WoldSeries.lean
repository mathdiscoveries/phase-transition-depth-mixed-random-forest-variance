/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Wold
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Continuous circle transforms and their wandering-subspace values
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open Real (pi)
open scoped ComplexConjugate
local notation "Strip" => Lp ℂ 2 stripMeasure

/-- Circle character indexed by a nonnegative Fourier mode. -/
noncomputable def wave (r : ℕ) (θ : ℝ) := Complex.exp (r * θ * Complex.I)

theorem wave_pow (r : ℕ) (θ : ℝ) :
    wave r θ = Complex.exp (θ * Complex.I)^r := by
  rw [wave,mul_assoc,Complex.exp_nat_mul]

@[simp] theorem wave_norm (r : ℕ) (θ : ℝ) : ‖wave r θ‖ = 1 := by
  rw [wave_pow,norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]

theorem wave_period (r : ℕ) : Function.Periodic (wave r) (2*Real.pi) := by
  intro x
  rw [wave_pow,wave_pow,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    add_mul,Complex.exp_periodic]

theorem wave_continuous (r : ℕ) : Continuous (wave r) := by unfold wave; fun_prop

theorem wave_conj (r : ℕ) (θ : ℝ) : conj (wave r θ) = wave r (-θ) := by
  rw [wave_pow,wave_pow,map_pow,← Complex.exp_conj]
  simp

variable {a : ℝ} {h : Strip}

theorem wave_summable (hh : Summable fun r => ‖woldCoeff a r h‖) (θ : ℝ) :
    Summable (fun r => wave r θ • woldCoeff a r h) := by
  apply Summable.of_norm
  simpa only [norm_smul,wave_norm,one_mul] using hh

theorem woldSum_bound (hh : Summable fun r => ‖woldCoeff a r h‖) (θ : ℝ) :
    ‖woldSum a h θ‖ ≤ ∑' r, ‖woldCoeff a r h‖ := by
  have hs : Summable (fun r => ‖wave r θ • woldCoeff a r h‖) := by
    simpa only [norm_smul,wave_norm,one_mul] using hh
  change ‖∑' i, wave i θ • woldCoeff a i h‖ ≤ _
  simpa only [norm_smul,wave_norm,one_mul] using norm_tsum_le_tsum_norm hs

theorem woldSum_continuous (hh : Summable fun r => ‖woldCoeff a r h‖) :
    Continuous (woldSum a h) :=
  continuous_tsum (f:=fun r θ => wave r θ • woldCoeff a r h)
    (fun r => (wave_continuous r).smul continuous_const) hh (by intros; simp [norm_smul])

theorem woldSum_periodic (a : ℝ) (h : Strip) :
    Function.Periodic (woldSum a h) (2*Real.pi) := by
  intro x
  exact tsum_congr fun r => congrArg (fun c : ℂ => c • woldCoeff a r h) (wave_period r x)

theorem woldSum_wandering (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hh : Summable fun r => ‖woldCoeff a r h‖) (θ : ℝ) :
    (shiftV a).adjoint (woldSum a h θ) = 0 := by
  have he := (shift_is_pure a ha ha').2.2.1
  exact ((shiftV a).adjoint.map_tsum (wave_summable hh θ)).trans (by simp [he])

/-- Exterior phase of the contribution at time index n. -/
noncomputable def response (a : ℝ) (f : ℕ → Strip) (n : ℕ) (θ : ℝ) :=
  wave (n+1) (-θ) • woldSum a (f n) θ

theorem profile_response (a ε : ℝ) (g : ℝ → ℝ) (θ : ℝ) :
    woldProfile a ε g θ =
      woldSum a gapSeed θ + ∑' n, response a (scatterTerm a ε g) n θ := by
  simp only [woldProfile,response,wave,Nat.cast_add,Nat.cast_one,Complex.ofReal_neg,
    mul_neg,neg_mul]

variable {f : ℕ → Strip}

theorem response_bound (hf : Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (f i.1)‖))
    (n : ℕ) (θ : ℝ) : ‖response a f n θ‖ ≤ ∑' r, ‖woldCoeff a r (f n)‖ := by
  rw [response,norm_smul,wave_norm,one_mul]
  exact woldSum_bound (a:=a) (h:=f n) (hf.prod_factor n) θ

theorem response_summable (hf : Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (f i.1)‖))
    (θ : ℝ) : Summable (fun n => response a f n θ) :=
  Summable.of_norm_bounded hf.prod fun n => response_bound hf n θ

set_option maxHeartbeats 500000 in
theorem profile_regular (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hh : Summable fun r => ‖woldCoeff a r gapSeed‖) {ε : ℝ} {g : ℝ → ℝ}
    (hf : Summable (fun i : ℕ × ℕ => ‖woldCoeff a i.2 (scatterTerm a ε g i.1)‖)) :
    Continuous (woldProfile a ε g) ∧ Function.Periodic (woldProfile a ε g) (2*Real.pi) ∧
    (∀ θ, (shiftV a).adjoint (woldProfile a ε g θ) = 0) := by
  let f := scatterTerm a ε g
  rw [show woldProfile a ε g = fun θ => woldSum a gapSeed θ + ∑' n, response a f n θ
    from funext (profile_response a ε g)]
  refine ⟨(woldSum_continuous hh).add (continuous_tsum (f:=response a f) ?_ hf.prod
    (response_bound hf)),?_,?_⟩
  · exact fun n => ((wave_continuous (n+1)).comp continuous_neg).smul
      (woldSum_continuous (hf.prod_factor n))
  · intro θ
    refine congrArg₂ (· + ·) (woldSum_periodic a gapSeed θ) (tsum_congr fun n => ?_)
    unfold response
    rw [← wave_conj,← wave_conj,wave_period,woldSum_periodic]
  · intro θ
    rw [map_add,woldSum_wandering ha ha' hh,zero_add,
      (shiftV a).adjoint.map_tsum (response_summable hf θ)]
    refine (tsum_congr (g := fun _ : ℕ => (0 : Strip)) ?_).trans tsum_zero
    intro n
    rw [response,map_smul,woldSum_wandering (h:=scatterTerm a ε g n) ha ha' (hf.prod_factor n),smul_zero]

end SpectralPhaseTransitionGeneralizedHermiteLaw
