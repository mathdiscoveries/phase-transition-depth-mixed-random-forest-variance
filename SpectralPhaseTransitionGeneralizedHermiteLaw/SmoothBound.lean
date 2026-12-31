/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.TruncatedTest

/-!
# A uniform estimate after a split with bounded density
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν m : Measure ℝ} [IsProbabilityMeasure ν] [IsFiniteMeasure m]

theorem smooth_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ (m : Measure ℝ) [IsFiniteMeasure m], ∀ M : ℝ, 0 ≤ M →
      m ≤ ENNReal.ofReal M • unitMeasure →
      ‖transferOp 0 m (envelope ν n)‖ ≤ M * (K * growthFactor ν ^ n) := by
  obtain ⟨K,hK,hk⟩ := envelope_edge hν
  have ha := zero_lt_one.trans (one_lt_growthFactor hν)
  refine ⟨K,hK,fun n m _ M hM hm => ?_⟩
  have hm' : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1 :=
    ae_iff.mpr (nonpos_iff_eq_zero.mp ((hm _).trans_eq (by
      rw [Measure.smul_apply,ae_iff.mp ae_unit_mem,smul_zero])))
  refine norm_of_tests (transfer_domination le_rfl (ae_iff.mp hm') 0 (envelope_pos hν n))
    (by positivity) ?_
  intro f hf hc
  obtain ⟨C,hb⟩ := hc
  have hc := (abs_nonneg _).trans (hb 0)
  let N := √(∫ y, f y ^ 2 ∂unitMeasure)
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  let B := M * (K * growthFactor ν ^ n)
  have ht : Tendsto (fun e : ℝ => B*(N+√e*C)) (𝓝[>] 0) (𝓝 (B*N)) := by
    simpa using ((show Continuous (fun e : ℝ => B*(N+√e*C)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  rw [transfer_test hm' _ hf hb]
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  have hi := integrable_test_re (envelope ν n) (measurable_endpointTest e) (endpointTest_bound he)
  have hj := integrable_test_re (envelope ν n) (measurable_pullTest hf) (pullTest_bound hm' hb)
  refine (integral_mono_ae hj ((hi.const_mul M).mul_const (N+√e*C)) ?_).trans ?_
  · filter_upwards [ae_unit_mem,envelope_pos hν n] with x hx hp
    have hl := (le_abs_self _).trans (pullTest_smoothing hM hm hf hb he ⟨hx.1.le,hx.2.le⟩)
    exact (mul_le_mul_of_nonneg_right hl ((norm_nonneg _).trans hp)).trans_eq (by unfold N; ring)
  · rw [integral_mul_const,integral_const_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk n e he) hM) (by positivity)

theorem strip_smooth (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ (m : Measure ℝ) [IsFiniteMeasure m], ∀ M : ℝ, 0 ≤ M →
      m ≤ ENNReal.ofReal M • unitMeasure →
      ‖stripOp m ((stripOp ν ^ n) gapSeed)‖ ≤ M * K * growthFactor ν ^ n := by
  obtain ⟨K,hK,hk⟩ := smooth_bound hν
  refine ⟨√2*K,by positivity,fun n m _ M hM hm => ?_⟩
  have hm' : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1 :=
    ae_iff.mpr (nonpos_iff_eq_zero.mp ((hm _).trans_eq (by
      rw [Measure.smul_apply,ae_iff.mp ae_unit_mem,smul_zero])))
  refine ((envelope_section hν n).step hm').norm_le.trans ?_
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hk n m M hM hm) (Real.sqrt_nonneg _)).trans_eq (by ring)

end SpectralPhaseTransitionGeneralizedHermiteLaw
