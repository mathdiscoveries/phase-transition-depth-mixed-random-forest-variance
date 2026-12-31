/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Pull
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Mass

/-!
# Testing the transfer against bounded measurable functions
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat


theorem integral_test_branch {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h : Lp ℂ 2 unitMeasure)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {C : ℝ} (hb : ∀ x, |ψ x| ≤ C) :
    ∫ x, ↑(ψ x) * branchValue 0 h x a ∂unitMeasure =
      ∫ x, ↑(cutTest ψ x a) * h x ∂unitMeasure := by
  let f := fun x => ↑(ψ x) * branchValue 0 h x a
  have hb' (x) : ‖(ψ x:ℂ)‖ ≤ C := by simpa using hb x
  have hi : Integrable f unitMeasure := by
    have hd : Measure.dirac a (Set.Ioo 0 1)ᶜ = 0 := by simp [ha]
    have hu : Integrable (fun x => branchValue 0 h x a) unitMeasure := by
      apply ((Lp.memLp (transferOp 0 (Measure.dirac a) h)).integrable one_le_two).congr
      simpa only [integral_dirac] using (transferOp_spec hd 0 h).2
    exact hu.bdd_mul (by fun_prop) (Eventually.of_forall hb')
  let c := fun u : ℝ => (u:ℂ) ^ (-(1/2) + Complex.I * (0:ℝ) : ℂ)
  have hl : (Set.Iio a).indicator f =ᵐ[unitMeasure]
      (Set.Ioo 0 (0+a)).indicator (fun x => c a * (↑(ψ x) * h ((x-0)/a))) := by
    filter_upwards [ae_unit_mem] with x hx
    by_cases e : x < a <;>
      simp [f, branchValue, hx.1, e, c, mul_left_comm, show x < a → ¬a < x from fun i => i.not_gt]
  have hr : (Set.Ioi a).indicator f =ᵐ[unitMeasure]
      (Set.Ioo a (a+(1-a))).indicator (fun x => c (1-a) * (↑(ψ x) * h ((x-a)/(1-a)))) := by
    filter_upwards [ae_unit_mem] with x hx
    by_cases e : a < x <;>
      simp [f, branchValue, hx.2, e, c, mul_left_comm, show a < x → ¬x < a from fun i => i.not_gt]
  have he (x : ℝ) : ↑(ψ x) * branchValue 0 h x a =
      (Set.Iio a).indicator f x + (Set.Ioi a).indicator f x := by
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [hx, hx.not_gt, f]
    · simp [branchValue]
    · simp [hx, hx.not_gt, f]
  simp_rw [he]
  rw [integral_add (hi.indicator measurableSet_Iio) (hi.indicator measurableSet_Ioi),
    integral_congr_ae hl, integral_congr_ae hr,
    integral_affine_test le_rfl ha.1 (by linarith [ha.2]) h _ (fun x => ↑(ψ x)),
    integral_affine_test ha.1.le (sub_pos.mpr ha.2) (by linarith) h _ (fun x => ↑(ψ x))]
  unfold c
  have ht (b l : ℝ) : Integrable (fun x => ↑(ψ (b+l*x)) * h x) unitMeasure :=
    ((Lp.memLp h).integrable one_le_two).bdd_mul
      (by apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall fun _ => hb' _)
  rw [half_power ha.1, half_power (sub_pos.mpr ha.2), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((ht 0 a).const_mul _) ((ht a (1-a)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp [cutTest,add_mul,mul_assoc]

theorem complex_transfer_test {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1) (h : Lp ℂ 2 unitMeasure)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {C : ℝ} (hb : ∀ x, |ψ x| ≤ C) :
    ∫ x, (ψ x:ℂ) * transferOp 0 m h x ∂unitMeasure =
      ∫ x, (pullTest m ψ x:ℂ) * h x ∂unitMeasure := by
  have hm' : m (Set.Ioo 0 1)ᶜ = 0 := ae_iff.mp hm
  have hb' (x) : ‖(ψ x:ℂ)‖ ≤ C := by simpa using hb x
  let F := fun x v => (ψ x:ℂ) * branchValue 0 h x v
  let G := fun x v => (cutTest ψ x v:ℂ) * h x
  have hi : Integrable (Function.uncurry F) (unitMeasure.prod m) :=
    (integrable_branchValue hm' 0 h).bdd_mul
      (by apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall fun _ => hb' _)
  have hj : Integrable (Function.uncurry G) (unitMeasure.prod m) := by
    refine (((Lp.memLp h).integrable one_le_two).comp_fst m).bdd_mul (c := √2*C)
      ((Complex.continuous_ofReal.measurable.comp (measurable_cutTest hψ)).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hm] with p hp
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (cutTest_bound hb _ _).trans
      (mul_le_mul_of_nonneg_right (sqrt_add_le ⟨hp.1.le,hp.2.le⟩) ((abs_nonneg _).trans (hb 0)))
  have eq : (∫ x, ∫ v, F x v ∂m ∂unitMeasure) = ∫ x, ∫ v, G x v ∂m ∂unitMeasure := by
    rw [integral_integral_swap hi, integral_integral_swap hj]
    exact integral_congr_ae (hm.mono fun v hv => integral_test_branch hv h hψ hb)
  refine Eq.trans ?_ (eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards [(transferOp_spec hm' 0 h).2] with x hx
    rw [hx,← integral_const_mul]
  · simp only [G, integral_mul_const,integral_complex_ofReal, pullTest]

/-- Duality in the real part of the complex transfer space, for the density argument. -/
theorem transfer_test {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : ∀ᵐ v ∂m, v ∈ Set.Ioo (0:ℝ) 1) (h : Lp ℂ 2 unitMeasure)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {C : ℝ} (hb : ∀ x, |ψ x| ≤ C) :
    ∫ x, ψ x * (transferOp 0 m h x).re ∂unitMeasure =
      ∫ x, pullTest m ψ x * (h x).re ∂unitMeasure := by
  have hb' (x) : ‖(ψ x:ℂ)‖ ≤ C := by simpa using hb x
  have ht : Integrable (fun x => (ψ x:ℂ) * transferOp 0 m h x) unitMeasure :=
    ((Lp.memLp _).integrable one_le_two).bdd_mul
      (by apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall hb')
  have hp : Integrable (fun x => (pullTest m ψ x:ℂ) * h x) unitMeasure :=
    ((Lp.memLp h).integrable one_le_two).bdd_mul
      (Complex.continuous_ofReal.measurable.comp (measurable_pullTest hψ)).aestronglyMeasurable
      (c := growthFactor m * C) (Eventually.of_forall fun x => by simpa using pullTest_bound hm hb x)
  have hEq := complex_transfer_test hm h hψ hb
  have e := congrArg (RCLike.re (K := ℂ)) hEq
  rw [← integral_re ht, ← integral_re hp] at e
  simpa only [Complex.re_ofReal_mul,show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl] using e

end SpectralPhaseTransitionGeneralizedHermiteLaw
