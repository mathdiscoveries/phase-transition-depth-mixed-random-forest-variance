/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Mass

/-!
# The growth factor belongs to the spectrum
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- The integral annihilates the range of the shifted operator and detects constants. -/
theorem growth_mem_spectrum {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0 : ℝ) 1) :
    (growthFactor ν : ℂ) ∈ spectrum ℂ (transferOp 0 ν) := by
  let E := Lp ℂ 2 unitMeasure
  let A : ℂ := growthFactor ν
  let T := transferOp 0 ν
  let f := classOf unitMeasure (fun _ => (1:ℂ))
  rw [spectrum.mem_iff]
  intro h
  obtain ⟨u,hu⟩ := h
  have he : (algebraMap ℂ (E →L[ℂ] E) A - T) * (↑(u⁻¹) : E →L[ℂ] E) = 1 := by
    rw [← show (u : E →L[ℂ] E) = algebraMap ℂ (E →L[ℂ] E) A - T from hu]
    exact u.mul_inv
  let g : E := (↑(u⁻¹) : E →L[ℂ] E) f
  have he' : A • g - T g = f := DFunLike.congr_fun he f
  have hrep : (fun x => A * g x - T g x) =ᵐ[unitMeasure] fun _ => (1:ℂ) := by
    have hf : f =ᵐ[unitMeasure] fun _ => (1:ℂ) := coeFn_classOf (memLp_const _)
    rw [← he'] at hf
    filter_upwards [hf, Lp.coeFn_smul A g, Lp.coeFn_sub (A • g) (T g)] with x hx ha hb
    rw [hb, Pi.sub_apply, ha, Pi.smul_apply, smul_eq_mul] at hx
    exact hx
  have hi := integral_congr_ae hrep
  rw [integral_sub (((Lp.memLp g).integrable one_le_two).const_mul _)
      ((Lp.memLp (T g)).integrable one_le_two), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hi
  unfold T A at hi
  rw [transfer_mass hν, sub_self] at hi
  exact zero_ne_one hi

theorem growth_le_radius {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (growthFactor ν) ≤ spectralRadius ℂ (transferOp 0 ν) := by
  rw [spectralRadius_eq_of_unital]
  have ha := one_lt_growthFactor hν
  have he : ENNReal.ofReal (growthFactor ν) = (‖(growthFactor ν : ℂ)‖₊ : ℝ≥0∞) := by
    change _ = ‖(growthFactor ν : ℂ)‖ₑ
    rw [← ofReal_norm (growthFactor ν : ℂ), Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [he]
  exact le_iSup₂_of_le _ (growth_mem_spectrum hν) le_rfl

end SpectralPhaseTransitionGeneralizedHermiteLaw
