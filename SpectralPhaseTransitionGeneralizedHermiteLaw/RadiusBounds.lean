/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Domination
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Forest

/-!
# Universal spectral bounds and the case of maximal singular radius
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem essential_le_radius {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) : essRadius T ≤ spectralRadius ℂ T := by
  rw [essRadius, spectralRadius_eq_of_unital]
  apply iSup₂_le
  intro z hz
  refine le_iSup₂_of_le z ?_ le_rfl
  rw [spectrum.mem_iff]
  rintro ⟨u,hu⟩
  change (u : E →L[ℂ] E) = z • 1 - T at hu
  apply hz
  refine ⟨↑(u⁻¹),?_,?_⟩
  · rw [← hu, u.inv_mul, sub_self]; exact isCompactOperator_zero
  · rw [← hu, u.mul_inv, sub_self]; exact isCompactOperator_zero

theorem radius_le_sqrt (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1)
    (t : ℝ) : spectralRadius ℂ (transferOp t ν) ≤ ENNReal.ofReal √2 := by
  have : Nontrivial (Lp ℂ 2 unitMeasure) := ⟨⟨_, _, unitOne_ne_zero⟩⟩
  have hn := transfer_norm_le (mem_ae_iff.mp (ae_unit_of_prob hν)) t
  rw [measure_univ, ENNReal.toReal_one, mul_one] at hn
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  change ‖z‖ₑ ≤ _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((spectrum.norm_le_norm_of_mem hz).trans hn)

theorem plain_growth_le_two (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1)
    (d : ℕ) [NeZero d] :
    limsup (fun D : ℕ => hsNormSq (forestOp d ν D) ^ (1 / (D : ℝ))) atTop ≤ 2 := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (ENNReal.rpow_le_rpow ((forest_operator_setup d ν hν).2.2.1 n)
    (by positivity : (0:ℝ) ≤ 1/n)).trans ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),
    ENNReal.rpow_one]

theorem dirac_norm (t : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (h : Lp ℂ 2 unitMeasure) :
    ‖transferOp t (Measure.dirac a) h‖ = √2 * ‖h‖ := by
  have hd : Measure.dirac a (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
  have hr : transferOp t (Measure.dirac a) h =ᵐ[unitMeasure] fun x => branchValue t h x a := by
    simpa only [integral_dirac] using (transferOp_spec hd t h).2
  have he := weighted_branch t ha h (fun _ => 1) measurable_const
  simp only [one_mul, one_add_one_eq_two] at he
  rw [← lintegral_congr_ae (hr.mono fun _ e => congrArg (fun z : ℂ => ‖z‖ₑ^2) e),
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_norm_sq, lintegral_norm_sq] at he
  have hsq := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat, toReal_enorm] at hsq
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rwa [mul_pow, Real.sq_sqrt (by positivity)]

theorem dirac_radius (t : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    spectralRadius ℂ (transferOp t (Measure.dirac a)) = ENNReal.ofReal √2 := by
  have : Nontrivial (Lp ℂ 2 unitMeasure) := ⟨⟨_, _, unitOne_ne_zero⟩⟩
  let T := transferOp t (Measure.dirac a)
  have he (n : ℕ) : ‖(T^n) unitOne‖ = (√2)^n * ‖unitOne‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T, mul_apply_eq_comp]
      change ‖transferOp t (Measure.dirac a) ((T ^ n) unitOne)‖ = _
      rw [dirac_norm t ha, ih, pow_succ',mul_assoc]
  refine le_antisymm (radius_le_sqrt _ (by simp [ha]) t) ?_
  apply ge_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl : (√2)^n ≤ ‖T^n‖ := by
    exact (le_of_mul_le_mul_right ((he n).symm.le.trans ((T^n).le_opNorm _))
      (norm_pos_iff.mpr unitOne_ne_zero))
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl (by positivity : (0:ℝ) ≤ 1/n))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),Real.rpow_one]

/-- All four assertions of the spectral bound in the maximal singular-radius case. -/
theorem maximal_singular_radius (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1) = 1) (hs : singularRadius ν = ENNReal.ofReal √2) :
    spectralRadius ℂ (transferOp 0 ν) = max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ∧
    (∀ t : ℝ, essRadius (transferOp t ν) ≤ max 1 (singularRadius ν)) ∧
    (∀ t : ℝ, spectralRadius ℂ (transferOp t ν) ≤
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν)) ∧
    ∀ (d : ℕ) [NeZero d],
      limsup (fun D : ℕ => hsNormSq (forestOp d ν D) ^ (1 / (D : ℝ))) atTop ≤
        max (ENNReal.ofReal (growthFactor ν)) (singularRadius ν) ^ 2 := by
  have he (t) := (radius_le_sqrt ν hν t).trans_eq hs.symm
  refine ⟨le_antisymm ((he 0).trans (le_max_right _ _)) (spectral_comparisons ν hν).1,
    fun t => (essential_le_radius _).trans ((he t).trans (le_max_right _ _)),
    fun t => (he t).trans (le_max_right _ _), fun d _ => (plain_growth_le_two ν hν d).trans ?_⟩
  have h : singularRadius ν ^ 2 = 2 := by
    rw [hs, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by norm_num), ENNReal.ofReal_ofNat]
  exact h.symm.le.trans (pow_le_pow_left' (le_max_right _ _) 2)

theorem singularRadius_dirac {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    singularRadius (Measure.dirac a) = ENNReal.ofReal √2 := by
  rw [singularRadius, Measure.singularPart_eq_self.mpr (mutuallySingular_dirac _ _), dirac_radius 0 ha]

end SpectralPhaseTransitionGeneralizedHermiteLaw
