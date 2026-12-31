/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.WoldSeries
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Scattering

/-!
# Reality of the normalized orbit and reflection of its Wold transform
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

open scoped ComplexConjugate
local notation "Strip" => Lp ℂ 2 stripMeasure
variable {a : ℝ}

theorem strip_conj (h : Strip) : (star h : Strip) =ᵐ[stripMeasure] fun p => conj (h p) :=
  Lp.coeFn_star h

theorem strip_conj_inner (h u : Strip) :
    inner ℂ (star h) (star u) = conj (inner ℂ h u) := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [strip_conj h,strip_conj u] with p hp hq
  rw [hp,hq]
  simp [RCLike.inner_apply]

theorem strip_conj_sub (h u : Strip) : star (h-u) = star h - star u := by
  apply Lp.ext
  filter_upwards [strip_conj (h-u),strip_conj h,strip_conj u,Lp.coeFn_sub h u,
    Lp.coeFn_sub (star h) (star u)] with p hp hi hj he he'
  rw [hp,he,he',Pi.sub_apply,Pi.sub_apply,hi,hj,map_sub]

theorem shift_conj (ha : a ∈ Set.Ioo (0:ℝ) 1) (h : Strip) :
    star (shiftV a h) = shiftV a (star h) := by
  have hd : Measure.dirac a (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
  have hs (u : Strip) : ∀ᵐ p ∂stripMeasure,
      shiftV a u p = (((√2)⁻¹ : ℝ) : ℂ) * stripValue u p a := by
    filter_upwards [(stripOp_spec hd u).2,
      Lp.coeFn_smul (((√2)⁻¹ : ℝ) : ℂ) (stripOp (Measure.dirac a) u)] with p hp he
    rw [shiftV,smul_apply,he,Pi.smul_apply,hp,integral_dirac,smul_eq_mul]
  have he := stripValue_congr hd (Lp.stronglyMeasurable (star h)).measurable
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable h).measurable)
    (strip_conj h)
  apply Lp.ext
  filter_upwards [strip_conj (shiftV a h),hs h,hs (star h),he] with p hp hi hj hk
  rw [ae_dirac_eq,Filter.eventually_pure] at hk
  rw [hp,hi,hj,hk]
  simp [stripValue,apply_ite (conj : ℂ → ℂ)]

theorem adjoint_conj (ha : a ∈ Set.Ioo (0:ℝ) 1) (h : Strip) :
    star ((shiftV a).adjoint h) = (shiftV a).adjoint (star h) := by
  apply ext_inner_right ℂ
  intro u
  rw [← star_star u,strip_conj_inner,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,← shift_conj ha (star u),strip_conj_inner]

theorem coeff_conj (ha : a ∈ Set.Ioo (0:ℝ) 1) (h : Strip) (r : ℕ) :
    star (woldCoeff a r h) = woldCoeff a r (star h) := by
  have he (n : ℕ) : star (((shiftV a).adjoint ^ n) h) =
      ((shiftV a).adjoint ^ n) (star h) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,adjoint_conj ha,ih]
  simp only [woldCoeff,sub_apply,one_apply_eq_self,mul_apply_eq_comp,
    strip_conj_sub,shift_conj ha,adjoint_conj ha,he]

theorem orbit_conj {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (ε : ℝ) (n : ℕ) :
    star (orbit ν ε n) = orbit ν ε n := by
  rw [orbit_eq]
  apply Lp.ext
  filter_upwards [strip_conj ((((√2 * ε)⁻¹ : ℝ) : ℂ) ^ n • ((stripOp ν)^n) gapSeed),
    Lp.coeFn_smul ((((√2 * ε)⁻¹ : ℝ) : ℂ) ^ n) (((stripOp ν)^n) gapSeed),
    strip_iterate hν n] with p hp he hi
  rw [hp,he,Pi.smul_apply,smul_eq_mul,hi.1]
  simp


theorem wave_even {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : ℕ → E} (hx : ∀ i j, conj (inner ℂ (x i) (x j)) = inner ℂ (x i) (x j))
    (θ : ℝ) (s : Finset ℕ) :
    ‖∑ i ∈ s, wave i (-θ) • x i‖^2 = ‖∑ i ∈ s, wave i θ • x i‖^2 := by
  have he (v : E) : (↑(‖v‖^2) : ℂ) = inner ℂ v v := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]; rfl
  apply Complex.ofReal_injective
  conv => rhs; rw [← Complex.conj_ofReal]
  simp only [he,sum_inner]
  simp only [inner_sum]
  simp only [inner_smul_left,inner_smul_right,map_sum,map_mul,hx,← wave_conj]

theorem wold_even (ha : a ∈ Set.Ioo (0:ℝ) 1) {h : Strip} (hr : star h = h)
    (hh : Summable fun r => ‖woldCoeff a r h‖) (θ : ℝ) :
    ‖woldSum a h (-θ)‖^2 = ‖woldSum a h θ‖^2 := by
  have hx (i j : ℕ) : conj (inner ℂ (woldCoeff a i h) (woldCoeff a j h)) =
      inner ℂ (woldCoeff a i h) (woldCoeff a j h) := by
    rw [← strip_conj_inner,coeff_conj ha,coeff_conj ha,hr]
  have ht (t : ℝ) := (wave_summable hh t).hasSum.tendsto_sum_nat.norm.pow 2
  exact tendsto_nhds_unique ((ht (-θ)).congr' (Eventually.of_forall fun n =>
    wave_even (x:=fun i => woldCoeff a i h) hx θ (Finset.range n))) (ht θ)

end SpectralPhaseTransitionGeneralizedHermiteLaw
