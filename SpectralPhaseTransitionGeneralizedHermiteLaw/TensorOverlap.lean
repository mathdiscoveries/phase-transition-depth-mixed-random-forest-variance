/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.TensorKernel
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Polarization

/-!
# Exact finite-depth overlaps from the one-dimensional kernels
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} [NeZero d]

theorem forest_overlap (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D E : ℕ) :
    ENNReal.ofReal (hsInner (forestOp d ν D) (forestOp d ν E)) =
      axisMean (fun k => axisMean (fun l => ∏ i : Fin d, pairOverlap ν (k i) (l i)) E 0) D 0 := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨hm,he,_⟩ := forest_kernel (d:=d) hν D
  obtain ⟨hn,hf,_⟩ := forest_kernel (d:=d) hν E
  rw [hsInner_kernel (K:=forestKernel d ν D) (L:=forestKernel d ν E) hm he hn hf]
  let μ := (cube d).prod (cube d)
  let F := fun (k l : Fin d → ℕ) p => axisProduct ν k p * axisProduct ν l p
  have hF (k l) : Measurable (F k l) :=
    (measurable_axisProduct ν k).mul (measurable_axisProduct ν l)
  let G := fun k p => axisMean (fun l => F k l p) E 0
  have hG (k) : Measurable (G k) := measurable_axisMean (F k) (hF k) E 0
  have hi : Integrable (fun p => forestKernel d ν D p.1 p.2 * forestKernel d ν E p.1 p.2) μ :=
    hm.integrable_mul hn
  have hp := fun (x y : Fin d → ℝ) => mul_nonneg (forestKernel_nonneg ν D x y) (forestKernel_nonneg ν E x y)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun p => hp p.1 p.2)]
  calc
    _ = ∫⁻ p, axisMean (fun k => G k p) D 0 ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [forest_axisMean hν D,forest_axisMean hν E] with p hD hE
      rw [ENNReal.ofReal_mul (forestKernel_nonneg ν D _ _),hD,hE,axisMean_pair]
    _ = _ := by
      rw [lintegral_axisMean μ G hG D 0]
      congr 1
      funext k
      unfold G
      rw [lintegral_axisMean μ (F k) (hF k) E 0]
      congr 1
      funext l
      exact axisProduct_overlap ν k l

theorem forest_overlap_nonneg (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D E : ℕ) :
    0 ≤ hsInner (forestOp d ν D) (forestOp d ν E) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨hm,he,_⟩ := forest_kernel (d:=d) hν D
  obtain ⟨hn,hf,_⟩ := forest_kernel (d:=d) hν E
  rw [hsInner_kernel (K:=forestKernel d ν D) (L:=forestKernel d ν E) hm he hn hf]
  exact integral_nonneg fun p => mul_nonneg
    (forestKernel_nonneg ν D p.1 p.2) (forestKernel_nonneg ν E p.1 p.2)

end SpectralPhaseTransitionGeneralizedHermiteLaw
