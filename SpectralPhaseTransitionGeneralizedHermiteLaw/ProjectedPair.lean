/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.RootPair
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProjectionLimit

/-!
# Relating the local integral to normalized pairs of fixed shifts
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "π" => Real.pi

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

/-- Principal term for the fixed shifts. The polynomial argument is the
residual factor of the common polynomial after removing its normalized root. -/
noncomputable def projectedPair (d : ℕ) [NeZero d] (ν : Measure ℝ) (v : ℝ → E)
    (δ : ℝ) (P : ℝ[X]) (m i j D : ℕ) : ℝ :=
  (∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, projectionWeight ν v P y *
    phaseProduct m i j ((growthFactor ν / (1 - growthFactor ν)) • (logSymbol ν y - 1)) *
    (‖logSymbol ν y‖ ^ 2)^D) / (2 * π)^d

theorem projectedPair_limit (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {v : ℝ → E} (hv : Continuous v) (he : v =ᶠ[𝓝 0] localVector ν)
    (P : ℝ[X]) (d : ℕ) [NeZero d] :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (k m : ℕ) (i j : Fin (k+1)),
      Tendsto (fun D : ℕ => (√D)^(d+m+m+i.val+j.val) * projectedPair d ν v δ P m i j D)
        atTop (𝓝 (gapBase d ν * P.eval (growthFactor ν)^2 * hermiteGram ν k m i j)) := by
  filter_upwards [local_projection_limit hν hf hs hv he P d] with δ hδ
  intro k m i j
  refine (hδ k m i j).congr' ?_
  filter_upwards with D
  simp only [projectedPair]
  rw [← mul_div_assoc,
    show d+m+m+i.val+j.val = d+(m+m+i.val+j.val) by omega,pow_add,mul_assoc,
    ← integral_const_mul ((√(D:ℝ))^(m+m+i.val+j.val))]
  congr 2
  apply setIntegral_congr_fun measurableSet_closedBall
  intro y _
  simp only [symbolRoot]
  rw [mul_smul,phaseProduct_scale]
  ring

/-- The remaining approximation concerns only fixed polynomial shifts.
The power needed in its error is independent of the optimization variables. -/
theorem gram_of_pair_error (hν : ν (Set.Ioo 0 1) = 1) (hf : 0 < acMass ν)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {v : ℝ → E} (hv : Continuous v) (he : v =ᶠ[𝓝 0] localVector ν)
    (k m : ℕ) (H P : ℝ[X]) (hp : P.eval (growthFactor ν) = leadValue (growthFactor ν) H)
    (hn : leadValue (growthFactor ν) H ≠ 0)
    (herr : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : Fin (k+1), Tendsto (fun D : ℕ =>
      (√D)^(d+m+m+i.val+j.val) * (rootPair d ν H i j D - projectedPair d ν v δ P m i j D))
        atTop (𝓝 0)) :
    Tendsto (depthGram d ν k m H) atTop (𝓝 (hermiteGram ν k m)) := by
  obtain ⟨δ,hδ,ha⟩ := ((projectedPair_limit hν hf hs hv he P d).and herr).exists
  have hb := (gap_constants d hν hf hs).2.2
  have hne := mul_ne_zero hb.ne' (pow_ne_zero 2 hn)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have ht := ((ha i j).add (hδ k m i j)).div_const
    (gapBase d ν * leadValue (growthFactor ν) H ^ 2)
  rw [hp,zero_add,mul_div_cancel_left₀ _ hne] at ht
  refine Tendsto.congr' ?_ ht
  filter_upwards [eventually_gt_atTop 0] with D hD
  rw [depthGram_entry d ν k m H hD,← mul_add,sub_add_cancel]


end SpectralPhaseTransitionGeneralizedHermiteLaw
