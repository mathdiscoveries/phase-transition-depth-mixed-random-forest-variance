/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Forest

/-!
# Factoring a nonnegative kernel integral over the coordinates
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ}

theorem cube_product (f : Fin d → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂cube d = ∏ i, ∫⁻ y, f i y ∂unitMeasure := by
  have hi : iIndepFun (fun i (x : Fin d → ℝ) => f i (x i)) (cube d) :=
    iIndepFun_pi (μ:=fun _ => unitMeasure) (X:=f) fun i => (hf i).aemeasurable
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
    (fun i => (hf i).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have he := measurePreserving_eval (fun _ : Fin d => unitMeasure) i
  exact (lintegral_map (μ:=cube d) (hf i) he.measurable).symm.trans
    (congrArg (fun m => ∫⁻ x, f i x ∂m) he.map_eq)

theorem cube_pair_product (f : Fin d → ℝ × ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ p, ∏ i, f i (p.1 i,p.2 i) ∂(cube d).prod (cube d) =
      ∏ i, ∫⁻ z, f i z ∂unitMeasure.prod unitMeasure := by
  have hm : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => ∏ i, f i (p.1 i,p.2 i) :=
    Finset.measurable_fun_prod _ fun i _ => (hf i).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  rw [lintegral_prod _ hm.aemeasurable]
  have he (x : Fin d → ℝ) := cube_product (fun i y => f i (x i,y))
    (fun i => (hf i).comp (measurable_prodMk_left (x:=x i)))
  simp_rw [he]
  refine (cube_product (fun i x => ∫⁻ y, f i (x,y) ∂unitMeasure)
    (fun i => (hf i).lintegral_prod_right')).trans ?_
  exact Finset.prod_congr rfl fun i _ => (lintegral_prod _ (hf i).aemeasurable).symm

end SpectralPhaseTransitionGeneralizedHermiteLaw
