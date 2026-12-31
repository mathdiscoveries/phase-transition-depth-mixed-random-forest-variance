/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.FourierBranch
public import SpectralPhaseTransitionGeneralizedHermiteLaw.StripL1
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Congr

/-!
# Fourier transformation commutes with the strip recursion
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


local notation "E" => Lp ℂ 2 unitMeasure
local notation "S" => Lp ℂ 2 stripMeasure

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem stripFourier_measurable (g : S) (t : ℝ) : Measurable (stripFourier g t) := by
  have hm : Measurable (fun p : ℝ × ℝ => Complex.exp (-Complex.I * t * p.2) * g p) :=
    Measurable.mul (by fun_prop) (Lp.stronglyMeasurable _).measurable
  exact hm.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable

theorem stripFourier_step (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1)
    {g : S} (hg : Integrable g stripMeasure) (t : ℝ) {h : E}
    (he : stripFourier g t =ᵐ[unitMeasure] h) :
    stripFourier (stripOp ν g) t =ᵐ[unitMeasure] transferOp t ν h := by
  have hn : ν (Set.Ioo 0 1)ᶜ = 0 := ae_iff.mp hν
  have hi : Integrable (fun p : ℝ × ℝ × ℝ => stripValue g (p.1,p.2.1) p.2.2)
      (unitMeasure.prod ((volume : Measure ℝ).prod ν)) :=
    ((measurePreserving_prodAssoc unitMeasure (volume : Measure ℝ) ν).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mp (stripValue_integrable hν hg)
  filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod (stripOp_spec hn g).2,
    branchValue_congr hn t (stripFourier_measurable g t) (Lp.stronglyMeasurable h).measurable he,
    (transferOp_spec hn t h).2] with x hx hs hb ht
  let F := fun s v : ℝ => Complex.exp (-Complex.I * t * s) * stripValue g (x,s) v
  have hf : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod ν) := by
    have hm := (stripValue_measurable g).comp (show Measurable
      (fun p : ℝ × ℝ => ((x,p.1),p.2)) by fun_prop)
    have hme : Measurable (Function.uncurry F) :=
      Measurable.mul (show Measurable (fun p : ℝ × ℝ => Complex.exp (-Complex.I * t * p.1)) by fun_prop) hm
    refine hx.mono hme.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    simp [Function.uncurry,F,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [ht]
  refine Eq.trans ?_ ((integral_integral_swap (f:=F) hf).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hs] with s hgs
    dsimp only [F]
    rw [hgs,integral_const_mul]
  · apply integral_congr_ae
    filter_upwards [hν,hb] with v hv hv'
    exact (transform_split g t x hv).trans hv'

/-- For each frequency the transformed iterates have canonical spatial L² representatives. -/
theorem iterate_transform (hν : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) (n : ℕ) :
    stripFourier (((stripOp ν)^n) gapSeed) t =ᵐ[unitMeasure]
      ((transferOp t ν)^n) (seed_frequency_mem t).toLp := by
  induction n with
  | zero =>
    simp only [pow_zero,one_apply_eq_self]
    refine EventuallyEq.trans ?_ (seed_frequency_mem t).coeFn_toLp.symm
    filter_upwards [ae_unit_mem,Measure.ae_ae_of_ae_prod coeFn_gapSeed] with x hx hg
    refine Eq.trans ?_ (seed_transform t hx).2
    apply integral_congr_ae
    filter_upwards [hg] with s hs
    rw [hs]
  | succ n ih =>
    rw [pow_succ',pow_succ' (transferOp t ν),mul_apply_eq_comp,
      mul_apply_eq_comp]
    exact stripFourier_step hν (iterate_integrable hν n) t ih


end SpectralPhaseTransitionGeneralizedHermiteLaw
