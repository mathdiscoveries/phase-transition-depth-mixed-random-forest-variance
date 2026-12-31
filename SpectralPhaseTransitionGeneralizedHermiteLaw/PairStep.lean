/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Weights

/-!
# A nonnegative kernel recursion for a pair of points in one coordinate
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- The two points must both lie on the same strict side of the cut. -/
noncomputable def pairStep (f : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) (v : ℝ) :=
  (if z.1 < v ∧ z.2 < v then ENNReal.ofReal v⁻¹ * f (z.1/v,z.2/v) else 0) +
  (if v < z.1 ∧ v < z.2 then ENNReal.ofReal (1-v)⁻¹ *
    f ((z.1-v)/(1-v),(z.2-v)/(1-v)) else 0)

theorem measurable_pairStep {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (pairStep f)) := by
  unfold Function.uncurry pairStep
  apply Measurable.add
  · exact Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd))
      (measurable_snd.inv.ennreal_ofReal.mul (hf.comp (by fun_prop))) measurable_const
  · exact Measurable.ite ((measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst)))
      ((measurable_const.sub measurable_snd).inv.ennreal_ofReal.mul (hf.comp (by fun_prop))) measurable_const

/-- One-dimensional recursion evaluated inside the open unit square. Off that square
the extension is determined by the same formula, starting from the constant one. -/
noncomputable def pairDepth (ν : Measure ℝ) : ℕ → ℝ × ℝ → ℝ≥0∞
  | 0 => fun _ => 1
  | n+1 => fun z => ∫⁻ v, pairStep (pairDepth ν n) z v ∂ν

theorem measurable_pairDepth (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    Measurable (pairDepth ν n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (measurable_pairStep ih).lintegral_prod_right'

variable {d : ℕ}

/-- Increase the remaining number of splits on a particular axis by one. -/
def bump (k : Fin d → ℕ) (i j : Fin d) := if j = i then k j + 1 else k j

/-- Contribution of a given cell followed by prescribed numbers of one-dimensional splits. -/
noncomputable def continuedCell (ν : Measure ℝ) (k : Fin d → ℕ) (u : List Bool)
    (x y : Fin d → ℝ) (ω : List Bool → Fin d × ℝ) :=
  (leaf ω u ×ˢ leaf ω u).indicator (fun p => ENNReal.ofReal (boxVol ω u)⁻¹ *
    ∏ i, pairDepth ν (k i) (localPoint ω u p.1 i,localPoint ω u p.2 i)) (x,y)

theorem measurable_continuedCell (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (k : Fin d → ℕ) (u : List Bool) (x y : Fin d → ℝ) :
    Measurable (continuedCell ν k u x y) := by
  classical
  have hm (z : Fin d → ℝ) : MeasurableSet {ω : List Bool → Fin d × ℝ | z ∈ leaf ω u} :=
    (measurable_leaf_family u).preimage (measurable_prodMk_right (y:=z))
  have hb := measurable_nodeBox (d:=d) u
  have hv : Measurable (fun ω : List Bool → Fin d × ℝ => boxVol ω u) :=
    Finset.measurable_fun_prod _ fun i _ =>
      ((measurable_pi_apply i).comp hb.snd).sub ((measurable_pi_apply i).comp hb.fst)
  have hp (z : Fin d → ℝ) (i : Fin d) :
      Measurable fun ω : List Bool → Fin d × ℝ => localPoint ω u z i :=
    (measurable_const.sub ((measurable_pi_apply i).comp hb.fst)).div
      (((measurable_pi_apply i).comp hb.snd).sub ((measurable_pi_apply i).comp hb.fst))
  unfold continuedCell
  simp only [Set.indicator_apply,Set.mem_prod]
  exact Measurable.ite ((hm x).inter (hm y)) (hv.inv.ennreal_ofReal.mul
    (Finset.measurable_fun_prod _ fun i _ => (measurable_pairDepth ν (k i)).comp
      ((hp x i).prodMk (hp y i)))) measurable_const

end SpectralPhaseTransitionGeneralizedHermiteLaw
