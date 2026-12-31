/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.ContinueTree
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Forest

/-!
# Recovering the expected forest kernel from the recursion
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {ν : Measure ℝ} {d : ℕ}

theorem cellKernel_nonneg (ω : List Bool → Fin d × ℝ) (u : List Bool)
    (x y : Fin d → ℝ) : 0 ≤ cellKernel ω u (x,y) :=
  Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) _

theorem treeKernel_nonneg (D : ℕ) (ω : List Bool → Fin d × ℝ) (x y : Fin d → ℝ) :
    0 ≤ treeKernel D ω (x,y) :=
  Finset.sum_nonneg fun _ _ => cellKernel_nonneg ω _ x y

theorem continued_zero {ω : List Bool → Fin d × ℝ} (hω : validTree ω) (u : List Bool)
    (x y : Fin d → ℝ) :
    continuedCell ν 0 u x y ω = ENNReal.ofReal (cellKernel ω u (x,y)) := by
  classical
  by_cases h : (x,y) ∈ leaf ω u ×ˢ leaf ω u <;>
    simp [continuedCell,cellKernel,h,pairDepth,leaf_volume hω]

variable [NeZero d] [IsProbabilityMeasure ν]

theorem forestKernel_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ) (x y : Fin d → ℝ) :
    0 ≤ forestKernel d ν D x y :=
  integral_nonneg fun ω => treeKernel_nonneg D ω x y

theorem continued_forest (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (D : ℕ) :
    ∀ᵐ p ∂(cube d).prod (cube d), ENNReal.ofReal (forestKernel d ν D p.1 p.2) =
      continuedLevel ν 0 D p.1 p.2 := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  have hc := (validTree_ae (d:=d) hν).mono fun _ hw => treeKernel_energy hw D
  have hj := joint_memLp (measurable_treeKernel D) (treeKernel_memLp D) hc
  filter_upwards [(hj.integrable (by norm_num)).prod_left_ae] with p hp
  change Integrable (fun ω => treeKernel D ω (p.1,p.2)) (treeLaw d ν) at hp
  rw [forestKernel,ofReal_integral_eq_lintegral_ofReal hp
    (Eventually.of_forall fun ω => treeKernel_nonneg D ω p.1 p.2)]
  unfold continuedLevel
  rw [← lintegral_finsetSum _ (f := fun w : Fin D → Bool =>
    continuedCell ν 0 (List.ofFn w) p.1 p.2) (fun _ _ => measurable_continuedCell ν _ _ _ _)]
  apply lintegral_congr_ae
  filter_upwards [validTree_ae hν] with ω hω
  rw [treeKernel,ENNReal.ofReal_sum_of_nonneg (fun _ _ => cellKernel_nonneg ω _ p.1 p.2)]
  exact Finset.sum_congr rfl fun _ _ => (continued_zero hω _ _ _).symm

theorem continued_root (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : Fin d → ℕ)
    {x y : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Ioo (0:ℝ) 1) :
    continuedLevel ν k 0 x y = ∏ i, pairDepth ν (k i) (x i,y i) := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  have hm (ω : List Bool → Fin d × ℝ) : (x,y) ∈ leaf ω [] ×ˢ leaf ω [] :=
    ⟨fun i _ => hx i,fun i _ => hy i⟩
  simp [continuedLevel,continuedCell,Set.indicator_of_mem (hm _),localPoint,boxVol,nodeBox]

end SpectralPhaseTransitionGeneralizedHermiteLaw
