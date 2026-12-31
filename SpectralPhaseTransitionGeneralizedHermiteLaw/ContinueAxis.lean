/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PairCell

/-!
# Averaging the two children at one specified coordinate
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} {ω : List Bool → Fin d × ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem continued_axis (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (hω : validTree ω)
    (k : Fin d → ℕ) (u : List Bool) (x y : Fin d → ℝ) (i : Fin d) :
    (∫⁻ v, continuedCell ν k (false::u) x y (Function.update ω u (i,v)) +
      continuedCell ν k (true::u) x y (Function.update ω u (i,v)) ∂ν) =
      continuedCell ν (bump k i) u x y ω := by
  have he (a : Fin d × ℝ) : leaf (Function.update ω u a) u = leaf ω u := by
    unfold leaf; rw [nodeBox_update ω u u a le_rfl]
  by_cases hxy : (x,y) ∈ leaf ω u ×ˢ leaf ω u
  · let z := fun j => (localPoint ω u x j,localPoint ω u y j)
    let B := ENNReal.ofReal (boxVol ω u)⁻¹ *
      ∏ j ∈ Finset.univ.erase i, pairDepth ν (k j) (z j)
    have hh : ∀ᵐ v ∂ν, continuedCell ν k (false::u) x y (Function.update ω u (i,v)) +
        continuedCell ν k (true::u) x y (Function.update ω u (i,v)) =
        B * pairStep (pairDepth ν (k i)) (z i) v := by
      filter_upwards [hν] with v hv
      have hω' := valid_update hω u (a:=(i,v)) hv
      rw [continued_pair hω' k u x y (by rw [he]; exact hxy.1) (by rw [he]; exact hxy.2)]
      simp only [B,z,Function.update_self,boxVol,localPoint,nodeBox_update ω u u _ le_rfl]
    have hm : Measurable (pairStep (pairDepth ν (k i)) (z i)) :=
      (measurable_pairStep (measurable_pairDepth ν (k i))).comp (measurable_prodMk_left (x:=z i))
    rw [lintegral_congr_ae hh,lintegral_const_mul _ hm,continuedCell,Set.indicator_of_mem hxy,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hb : ∏ j ∈ Finset.univ.erase i, pairDepth ν (bump k i j) (z j) =
        ∏ j ∈ Finset.univ.erase i, pairDepth ν (k j) (z j) :=
      Finset.prod_congr rfl fun j hj => by simp [bump,(Finset.mem_erase.mp hj).1]
    change B * _ = _ * (pairDepth ν (bump k i i) (z i) *
      ∏ j ∈ Finset.univ.erase i, pairDepth ν (bump k i j) (z j))
    rw [hb,show bump k i i = k i + 1 by simp [bump],pairDepth]
    unfold B
    rw [mul_assoc,mul_comm (∏ j ∈ Finset.univ.erase i, pairDepth ν (k j) (z j))]
  · have hzero : continuedCell ν (bump k i) u x y ω = 0 := Set.indicator_of_notMem hxy _
    rw [hzero]
    refine Eq.trans ?_ (lintegral_zero_fun (μ:=ν))
    apply lintegral_congr_ae
    filter_upwards [hν] with v hv
    have hz (b : Bool) : continuedCell ν k (b::u) x y (Function.update ω u (i,v)) = 0 := by
      apply Set.indicator_of_notMem
      rw [Set.mem_prod,child_mem (valid_update hω u (a:=(i,v)) hv),
        child_mem (valid_update hω u (a:=(i,v)) hv),he]
      exact fun h => hxy ⟨h.1.1,h.2.1⟩
    rw [hz,hz,add_zero]; rfl

end SpectralPhaseTransitionGeneralizedHermiteLaw
