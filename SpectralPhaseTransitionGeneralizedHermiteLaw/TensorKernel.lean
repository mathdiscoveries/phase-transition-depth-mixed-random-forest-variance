/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PairForest
public import SpectralPhaseTransitionGeneralizedHermiteLaw.AxisMean
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ProductEnergy

/-!
# Forest kernels as means over one-dimensional split counts
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Product kernel for a fixed vector of split counts. -/
noncomputable def axisProduct (ν : Measure ℝ) (k : Fin d → ℕ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ≥0∞ :=
  ∏ i, pairDepth ν (k i) (p.1 i,p.2 i)

theorem measurable_axisProduct (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : Fin d → ℕ) :
    Measurable (axisProduct ν k) :=
  Finset.measurable_fun_prod _ fun i _ => (measurable_pairDepth ν (k i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Univariate kernel overlap in the nonnegative extended reals. -/
noncomputable def pairOverlap (ν : Measure ℝ) (m n : ℕ) :=
  ∫⁻ z, pairDepth ν m z * pairDepth ν n z ∂unitMeasure.prod unitMeasure

theorem axisProduct_overlap (ν : Measure ℝ) [IsProbabilityMeasure ν] (k l : Fin d → ℕ) :
    ∫⁻ p, axisProduct ν k p * axisProduct ν l p ∂(cube d).prod (cube d) =
      ∏ i, pairOverlap ν (k i) (l i) := by
  simp only [axisProduct,← Finset.prod_mul_distrib]
  exact cube_pair_product (fun i z => pairDepth ν (k i) z * pairDepth ν (l i) z)
    (fun i => (measurable_pairDepth ν _).mul (measurable_pairDepth ν _))

variable [NeZero d]

theorem continued_axisMean (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (k : Fin d → ℕ) (D : ℕ) {x y : Fin d → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Ioo (0:ℝ) 1) :
    continuedLevel ν k D x y = axisMean (fun l => axisProduct ν l (x,y)) D k := by
  induction D generalizing k with
  | zero => exact continued_root ν k hx hy
  | succ D ih => simp only [continued_succ hν,axisMean,ih]

theorem forest_axisMean (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D : ℕ) :
    ∀ᵐ p ∂(cube d).prod (cube d), ENNReal.ofReal (forestKernel d ν D p.1 p.2) =
      axisMean (fun k => axisProduct ν k p) D 0 := by
  have h : ∀ᵐ x ∂cube d, ∀ i, x i ∈ Set.Ioo (0:ℝ) 1 :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => unitMeasure) i).ae ae_unit_mem
  filter_upwards [continued_forest hν D,Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp hx hy
  exact hp.trans (continued_axisMean hν 0 D hx hy)

end SpectralPhaseTransitionGeneralizedHermiteLaw
