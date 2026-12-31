/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.OrderBounds

/-!
# Excluding peripheral eigenvectors after removing a positive two-step contribution
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "Op" => (E →L[ℂ] E)
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem positive_equality {z : ℂ} (h : ‖z‖ ≤ z.re) : z = (z.re:ℂ) := by
  refine Complex.ext rfl ?_
  exact Complex.abs_re_eq_norm.mp (le_antisymm (Complex.abs_re_le_norm z) (h.trans (le_abs_self _)))

/-- Rule out a second direction for the square by testing the mass of the first-step defect. -/
theorem square_simple (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν)) (g : E)
    (hg : (transferOp 0 ν ^ 2) g = (growthFactor ν:ℂ)^2 • g) :
    g = spatialMass g • localVector ν 0 := by
  have hz := (vector_region hν hs).self_of_nhds
  obtain ⟨hm,he⟩ := vector_equations hν 0 hz.1 hz.2
  rw [massFactor_zero hν] at he
  let T := transferOp 0 ν
  let a := (growthFactor ν:ℂ)
  let f := T g - a • g
  have hf : spatialMass f = 0 := by
    simp [f,T,spatialMass_transfer hν,massFactor_zero hν,a]
  have htf : T f = (-a) • f := by
    have h : T (T g) = a^2 • g := by simpa only [T,a,sq,mul_apply_eq_comp] using hg
    rw [show T f = T (T g) - a • T g by unfold f; rw [map_sub,map_smul],h,neg_smul]
    unfold f
    rw [smul_sub,smul_smul,sq]
    abel
  rw [massFactor_zero hν] at hz
  have hf' := mass_detects hν 0 (show 1 < ‖-a‖ by rw [norm_neg]; exact hz.1) htf
    ((spatialMass_apply _).symm.trans hf)
  have he' : transferOp 0 ν g = a • g := sub_eq_zero.mp hf'
  apply sub_eq_zero.mp
  apply mass_detects hν 0 hz.1
  · rw [map_sub,he',map_smul,he,smul_sub,smul_comm (spatialMass g)]
  · rw [← spatialMass_apply,map_sub,map_smul,hm,smul_eq_mul,mul_one,sub_self]

/-- Equality in the comparison forces the modulus to be stationary and the
removed part to annihilate it. -/
theorem block_injective (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {B K : Op} (hb : Controls B B) (hk : Controls K K)
    (he : B + K = transferOp 0 ν ^ 2) (hn : K (localVector ν 0) ≠ 0)
    {z : ℂ} (hz : growthFactor ν ^ 2 ≤ ‖z‖) (f : E) (hf : B f = z • f) : f = 0 := by
  obtain ⟨g,hg,_⟩ := absolute_vector f
  have ha : ∀ᵐ x ∂unitMeasure, ‖f x‖ ≤ (g x).re := hg.mono fun _ h => by simp [h]
  have hp : ∀ᵐ x ∂unitMeasure, ‖g x‖ ≤ (g x).re := hg.mono fun _ h => by simp [h]
  have hbf := hb ha
  rw [hf] at hbf
  let T := transferOp 0 ν ^ 2
  have hi := ((Lp.memLp f).integrable one_le_two).norm
  have hj := (Lp.memLp (T g)).integrable one_le_two
  have hsum : T g =ᵐ[unitMeasure] fun x => B g x + K g x := by
    unfold T
    rw [← he,add_apply]
    exact Lp.coeFn_add _ _
  have hu : ∀ᵐ x ∂unitMeasure, growthFactor ν^2 * ‖f x‖ + ‖K g x‖ ≤ (T g x).re := by
    filter_upwards [hbf,Lp.coeFn_smul z f,hk hp,hsum] with x hx hy hm hn'
    rw [hy,Pi.smul_apply,norm_smul] at hx
    rw [hn',Complex.add_re]
    exact add_le_add ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans hx) hm
  have hx : (fun x => growthFactor ν^2 * ‖f x‖) =ᵐ[unitMeasure] fun x => (T g x).re := by
    refine (integral_eq_iff_of_ae_le (hi.const_mul _) hj.re
      (hu.mono fun _ h => (le_add_of_nonneg_right (norm_nonneg _)).trans h)).mp ?_
    rw [integral_const_mul,integral_re hj]
    unfold T
    rw [sq (transferOp 0 ν),mul_apply_eq_comp,transfer_mass hν,transfer_mass hν,integral_congr_ae hg,
      integral_complex_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul]
    rw [sq,mul_assoc]
    rfl
  have hkg : K g = 0 := by
    apply Lp.ext
    filter_upwards [hu,hx,Lp.coeFn_zero ℂ 2 unitMeasure] with x h h' hz'
    rw [hz']
    exact norm_le_zero_iff.mp ((add_le_iff_nonpos_right _).mp (h.trans_eq h'.symm))
  have htg : T g = (growthFactor ν:ℂ)^2 • g := by
    apply Lp.ext
    filter_upwards [hx,hg,Lp.coeFn_smul ((growthFactor ν:ℂ)^2) g,
      ((controls_transfer hν 0).pow 2 hp : ∀ᵐ x ∂unitMeasure, ‖T g x‖ ≤ (T g x).re)]
      with x h h' hy hz'
    rw [positive_equality hz',← h,hy,Pi.smul_apply,h',smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_pow]
  have heq := square_simple hν hs g htg
  rw [heq,map_smul] at hkg
  have hg0 : g = 0 := by rw [heq,(smul_eq_zero.mp hkg).resolve_right hn,zero_smul]
  rw [hg0] at ha
  apply Lp.ext
  filter_upwards [ha,Lp.coeFn_zero ℂ 2 unitMeasure] with x hx' hz'
  rw [hz',Pi.zero_apply,Complex.zero_re] at hx'
  exact (norm_le_zero_iff.mp hx').trans hz'.symm



/-- Apply the compact perturbation alternative after removal of the stationary mass. -/
theorem block_radius (hν : ∀ᵐ a ∂ν, a ∈ Set.Ioo (0:ℝ) 1)
    (hs : singularRadius ν < ENNReal.ofReal (growthFactor ν))
    {B K : Op} (hb : Controls B B) (hk : Controls K K)
    (he : B + K = transferOp 0 ν ^ 2) (hn : K (localVector ν 0) ≠ 0)
    (hc : IsCompactOperator K) :
    spectralRadius ℂ B < ENNReal.ofReal (growthFactor ν ^ 2) := by
  have : Nontrivial E := ⟨unitOne,0,fun h => one_ne_zero (α := ℂ)
    (spatialMass_unit.symm.trans (by rw [h,map_zero]))⟩
  have ha := one_lt_growthFactor hν
  obtain ⟨z,hz,hz'⟩ := spectrum.exists_nnnorm_eq_spectralRadius B
  rw [← hz']
  change ‖z‖ₑ < _
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  by_contra! hle
  have hu : IsUnit (z • 1 - massFree ν 0 ^ 2) := by
    by_contra h
    have hm : z ∈ spectrum ℂ (massFree ν 0 ^ 2) := spectrum.mem_iff.mpr h
    rw [spectrum.map_pow] at hm
    obtain ⟨w,hw,rfl⟩ := hm
    rw [norm_pow] at hle
    have hw' : growthFactor ν ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    exact spectrum.mem_iff.mp hw (massFree_unit hν 0 (ha.trans_le hw')
      (by rw [← ofReal_norm]; exact hs.trans_le (ENNReal.ofReal_le_ofReal hw')))
  let P := massFactor ν 0 • spatialMass.smulRight unitOne
  have hp : IsCompactOperator P :=
    (isCompactOperator_of_locallyCompactSpace_dom spatialMass).continuous_comp
      (g := fun x : ℂ => massFactor ν 0 • x • unitOne) (by fun_prop)
  have hp' : P * massFree ν 0 = 0 := by
    ext1 f
    simp [P,mul_apply_eq_comp,spatialMass_free hν]
  have hx : z • 1 - B = (z • 1 - massFree ν 0 ^ 2) - (transferOp 0 ν * P - K) := by
    have hid : massFree ν 0 ^ 2 = transferOp 0 ν ^ 2 - transferOp 0 ν * P := by
      rw [sq,show massFree ν 0 * massFree ν 0 =
        (transferOp 0 ν - P) * massFree ν 0 from rfl,sub_mul,hp',sub_zero]
      rw [sq,← mul_sub]
      rfl
    rw [hid,← he]
    abel
  apply spectrum.mem_iff.mp hz
  change IsUnit (z • 1 - B)
  rw [hx]
  apply unit_sub_compact _ _ hu ((hp.continuous_comp (transferOp 0 ν).continuous).sub hc)
  intro f hf
  rw [← hx,sub_apply,smul_apply,one_apply_eq_self,sub_eq_zero] at hf
  exact block_injective hν hs hb hk he hn hle f hf.symm


end SpectralPhaseTransitionGeneralizedHermiteLaw
