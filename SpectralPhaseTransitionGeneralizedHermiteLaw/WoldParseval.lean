/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldSeries
public import SpectralPhaseTransitionGeneralizedHermiteLaw.CircleMinimum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parseval identity for the absolutely convergent Wold series
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate
local notation "Strip" => Lp ℂ 2 stripMeasure
local notation "π" => Real.pi

theorem wave_orthogonal (m n : ℕ) :
    (∫ θ, conj (wave m θ) * wave n θ ∂angleMeasure) =
      if m = n then ((2*π:ℝ):ℂ) else 0 := by
  rw [angleMeasure,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst n
    simp only [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_norm,one_pow,
      Complex.ofReal_one,intervalIntegral.integral_const]
    rw [Complex.real_smul,mul_one]
    congr 1
    ring
  let c := ((n:ℂ)-m)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h))
    Complex.I_ne_zero
  have he (θ : ℝ) : conj (wave m θ) * wave n θ = Complex.exp (c*θ) := by
    rw [wave_conj,wave,wave,← Complex.exp_add,Complex.ofReal_neg]
    congr 1
    unfold c
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc,← he,← he]
  have hv (r : ℕ) : wave r π = wave r (-π) := by
    simpa only [show -π+2*π = π by ring] using wave_period r (-π)
  rw [hv m,hv n,sub_self,zero_div]

theorem wave_finite {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ℕ) (x : ℕ → E) :
    (∫ θ, ‖∑ i ∈ s, wave i θ • x i‖^2 ∂angleMeasure) = 2*π * ∑ i ∈ s, ‖x i‖^2 := by
  have hi (i j : ℕ) : Integrable
      (fun θ => conj (wave i θ) * wave j θ * inner ℂ (x i) (x j)) angleMeasure := by
    have hc : Continuous fun θ => conj (wave i θ) * wave j θ * inner ℂ (x i) (x j) :=
      ((wave_continuous i).star.mul (wave_continuous j)).mul continuous_const
    exact (hc.integrableOn_Icc (μ:=volume) (a:=-π) (b:=π)).mono_set Set.Ioc_subset_Icc_self
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he (v : E) : (↑(‖v‖^2) : ℂ) = inner ℂ v v := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]; rfl
  simp only [he,sum_inner]
  simp only [inner_sum]
  simp only [inner_smul_left]
  simp only [inner_smul_right,← mul_assoc]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  rw [Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp only [integral_mul_const,wave_orthogonal,ite_mul,zero_mul,Finset.sum_ite_eq,
    ite_eq_left hi',Complex.ofReal_mul,he]


theorem angle_energy_limit {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {v : ℝ → E} {f : ℕ → ℝ → E} {u : ℕ → ℝ} {A : ℝ}
    (hv : Continuous v) (hf : ∀ n, Continuous (f n))
    (hA : ∀ θ, ‖v θ‖ ≤ A) (hu : Summable u) (hb : ∀ n θ, ‖f n θ‖ ≤ u n) :
    Tendsto (fun n : ℕ => ∫ θ, ‖v θ + ∑ i ∈ Finset.range n, f i θ‖^2 ∂angleMeasure)
      atTop (𝓝 (∫ θ, ‖v θ + ∑' i, f i θ‖^2 ∂angleMeasure)) := by
  have : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  apply tendsto_integral_of_dominated_convergence (fun _ => (A + ∑' i, u i)^2)
    (fun n => ((hv.add (continuous_finsetSum _ fun i _ => hf i)).norm.pow 2).aestronglyMeasurable)
    (integrable_const _)
  · intro n
    filter_upwards with θ
    change ‖‖v θ + ∑ i ∈ Finset.range n, f i θ‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (hA θ)
      ((norm_sum_le _ _).trans ?_))) _
    exact (Finset.sum_le_sum fun i _ => hb i θ).trans (hu.sum_le_tsum _
      fun i _ => (norm_nonneg _).trans (hb i θ))
  · filter_upwards with θ
    have hs := Summable.of_norm_bounded hu (fun i => hb i θ)
    exact (tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat).norm.pow 2

theorem wold_parseval {a : ℝ} {h : Strip} (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha' : a ≠ 1/2)
    (hh : Summable fun r => ‖woldCoeff a r h‖) :
    (∫ θ, ‖woldSum a h θ‖^2 ∂angleMeasure) = 2*π * ‖h‖^2 := by
  have ht := angle_energy_limit (v:=fun _ => (0:Strip))
    (f:=fun i θ => wave i θ • woldCoeff a i h) (A:=0) continuous_const
    (fun i => (wave_continuous i).smul continuous_const) (by simp) hh (by simp [norm_smul])
  simp only [zero_add,wave_finite] at ht
  exact tendsto_nhds_unique ht
    (tendsto_const_nhds.mul (((shift_is_pure a ha ha').2.2.2 h).tendsto_sum_nat))

end SpectralPhaseTransitionGeneralizedHermiteLaw
