/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Forest
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Weights

/-!
# Row estimates for expectations of tree kernels
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Pair with the average itself and apply Cauchy–Schwarz before integrating over cuts. -/
theorem average_real_norm {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {F : X → Y → ℝ}
    (hm : Measurable (Function.uncurry F)) {g : Lp ℝ 2 μ}
    (hg : g =ᵐ[μ] fun x => ∫ a, F x a ∂ν) {w : Y → ℝ≥0∞}
    (he : ∀ᵐ a ∂ν, ∫⁻ x, ‖F x a‖ₑ ^ 2 ∂μ ≤ w a ^ 2) :
    ‖g‖ₑ ≤ ∫⁻ a, w a ∂ν := by
  by_cases hn : ‖g‖ₑ = 0
  · exact hn.le.trans bot_le
  apply (ENNReal.mul_le_mul_iff_right hn enorm_ne_top).mp
  have hgm := (Lp.stronglyMeasurable g).measurable.enorm
  rw [← sq, ← lintegral_real_sq, ← lintegral_const_mul' _ _ enorm_ne_top]
  calc
    _ ≤ ∫⁻ x, ∫⁻ a, ‖g x‖ₑ * ‖F x a‖ₑ ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hg] with x hx
      rw [sq, lintegral_const_mul' _ _ enorm_ne_top]
      exact mul_le_mul_right (by rw [hx]; exact enorm_integral_le_lintegral_enorm _) _
    _ ≤ _ := by
      rw [lintegral_lintegral_swap ((hgm.comp measurable_fst).mul hm.enorm).aemeasurable]
      apply lintegral_mono_ae
      filter_upwards [he] with a ha
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (g := fun x => ‖F x a‖ₑ) hgm.aemeasurable (hm.comp measurable_prodMk_right).enorm.aemeasurable
      simp only [Pi.mul_apply, ENNReal.rpow_two, lintegral_real_sq] at h
      have hs : ∀ r : ℝ≥0∞, (r ^ 2) ^ (1/(2:ℝ)) = r := fun r => by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      rw [hs] at h
      exact h.trans (mul_le_mul_right ((ENNReal.rpow_le_rpow ha (by positivity : (0:ℝ) ≤ 1/2)).trans_eq
        (hs _)) _)


variable {d : ℕ} {ω : List Bool → Fin d × ℝ}

theorem cell_row_energy (hω : validTree ω) (u : List Bool) {x : Fin d → ℝ}
    (hx : x ∈ leaf ω u) :
    ∫⁻ y, ‖cellKernel ω u (x,y)‖ₑ^2 ∂cube d = ENNReal.ofReal (√(boxVol ω u))⁻¹ ^ 2 := by
  have hp := boxVol_pos hω u
  have he (y) : ‖cellKernel ω u (x,y)‖ₑ^2 =
      (leaf ω u).indicator (fun _ => ENNReal.ofReal (boxVol ω u)⁻¹ ^ 2) y := by
    classical
    by_cases hy : y ∈ leaf ω u <;>
      simp [cellKernel,hx,hy,leaf_volume hω,← ofReal_norm,
        Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  simp_rw [he]
  rw [lintegral_indicator (measurable_leaf ω u),setLIntegral_const,
    ← ofReal_measureReal (measure_ne_top _ _),leaf_volume hω,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity),inv_pow,inv_pow,Real.sq_sqrt hp.le]
  congr 1
  field_simp

theorem tree_row_bound (hω : validTree ω) (x : Fin d → ℝ) {w : ℝ → ℝ}
    (hw : ∀ t, 1 ≤ w t) (D : ℕ) :
    ∫⁻ y, ‖treeKernel D ω (x,y)‖ₑ^2 ∂cube d ≤
      (∑ i : Fin D → Bool, cellWeight w ω (List.ofFn i) x)^2 := by
  by_cases hx : ∃ i : Fin D → Bool, x ∈ leaf ω (List.ofFn i)
  · obtain ⟨i,hi⟩ := hx
    simp_rw [treeKernel_at hω hi]
    rw [cell_row_energy hω _ hi]
    apply pow_le_pow_left'
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin D → Bool =>
      cellWeight w ω (List.ofFn j) x) (fun _ _ => bot_le) (Finset.mem_univ i))
    rw [cellWeight,Set.indicator_of_mem hi]
    exact le_mul_of_one_le_right' (Finset.one_le_prod fun _ _ =>
      ENNReal.one_le_ofReal.mpr (hw _))
  · push Not at hx
    have hz (y : Fin d → ℝ) : treeKernel D ω (x,y) = 0 :=
      Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h => hx i h.1) _
    simp [hz]

end SpectralPhaseTransitionGeneralizedHermiteLaw
