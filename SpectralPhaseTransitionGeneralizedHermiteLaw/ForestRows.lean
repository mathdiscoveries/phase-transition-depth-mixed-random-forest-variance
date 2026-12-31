/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import SpectralPhaseTransitionGeneralizedHermiteLaw.RowAverage
public import SpectralPhaseTransitionGeneralizedHermiteLaw.WeightExpectation

/-!
# Integrating row bounds against a product weight
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {R : ℝ} {d : ℕ} [NeZero d]

theorem integrated_level {Y X I : Type} [MeasurableSpace Y] [MeasurableSpace X]
    [Fintype I] (m : Measure Y) (x : X) (f : I → Y → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    (∫⁻ y, ∑ i, f i y x ∂m) = ∑ i, ∫⁻ y, f i y x ∂m :=
  lintegral_finsetSum _ (fun i _ => (hf i).comp (measurable_prodMk_right (y:=x)))

theorem measurable_row {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    (f : Y → X × X → ℝ) (h : Measurable (Function.uncurry f)) (x : X) :
    Measurable (Function.uncurry (fun y ω => f ω (x,y))) :=
  h.comp (measurable_snd.prodMk ((measurable_const (a:=x)).prodMk measurable_fst))

theorem forest_row_bound (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    {w : ℝ → ℝ} (hw : Measurable w) (hw' : ∀ y, 1 ≤ w y) (hp : 0 ≤ R)
    (hs : ∀ᵐ y ∂unitMeasure, ∫⁻ v, ENNReal.ofReal (weightStep w y v) ∂ν ≤
      ENNReal.ofReal R * ENNReal.ofReal (w y)) (D : ℕ) :
    ∀ᵐ x ∂cube d, (∫ y, forestKernel d ν D x y ^ 2 ∂cube d) ≤
      (∏ j, w (x j)^2) * (R ^ 2) ^ D := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  filter_upwards [level_weight (d:=d) hν hw hw' hs D,
    kernel_rows (K := forestKernel d ν D) (forest_kernel hν D).1] with x hx hr
  let F := fun (y : Fin d → ℝ) ω => treeKernel D ω (x,y)
  have hm : Measurable (Function.uncurry F) :=
    measurable_row (treeKernel D) (measurable_treeKernel D) x
  have h : ‖classOf (cube d) (forestKernel d ν D x)‖ₑ ≤
      ENNReal.ofReal R ^ D * ∏ j, ENNReal.ofReal (w (x j)) := by
    refine le_trans (average_real_norm (ν:=treeLaw d ν) (F:=F)
      (w:=fun ω => ∑ i : Fin D → Bool, cellWeight w ω (List.ofFn i) x) hm (coeFn_classOf hr)
      ((validTree_ae hν).mono fun ω hω => tree_row_bound hω x hw' D)) ?_
    exact (integrated_level (treeLaw d ν) x
      (fun (i : Fin D → Bool) ω => cellWeight w ω (List.ofFn i))
      (fun i => cellWeight_measurable hw (List.ofFn i))).trans_le hx
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)) h
  have hw0 (y) := zero_le_one.trans (hw' y)
  simp only [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_prod,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (hw0 _)] at ht
  rw [← row_norm_sq hr]
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq ?_
  rw [mul_pow,Finset.prod_pow, pow_right_comm,mul_comm]

theorem hs_growth (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hR : max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) < ENNReal.ofReal R)
    (d : ℕ) [NeZero d] :
    ∃ C : ℝ, ∀ D : ℕ, hsNormSq (forestOp d ν D) ≤ ENNReal.ofReal (C * (R ^ 2) ^ D) := by
  obtain ⟨w,hw,hi,hw',hs⟩ := exists_weight hν hR
  have hp := (ENNReal.ofReal_pos.mp (bot_le.trans_lt hR)).le
  let W := fun x : Fin d → ℝ => ∏ j, w (x j)^2
  have hW : Integrable W (cube d) :=
    Integrable.fintype_prod (f := fun _ : Fin d => fun y => w y ^ 2) (fun _ => hi.integrable_sq)
  refine ⟨∫ x, W x ∂cube d,fun D => ?_⟩
  obtain ⟨hm,he,_⟩ := forest_kernel (d:=d) hν D
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  rw [hsNormSq_kernel (K := forestKernel d ν D) hm he,integral_prod _ hm.integrable_sq,
    ← integral_mul_const]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae hm.integrable_sq.integral_prod_left
    (hW.mul_const _) (forest_row_bound hν hw hw' hp hs D))

end SpectralPhaseTransitionGeneralizedHermiteLaw
