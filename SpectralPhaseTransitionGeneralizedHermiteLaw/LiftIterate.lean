/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LiftBranch

/-!
# The iterated strip operator represents the pair kernel
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- A complex number represents a nonnegative extended real, with finiteness
encoded by equality to its extended norm. -/
def Represents (z : ℂ) (u : ℝ≥0∞) : Prop := z = (‖z‖ : ℂ) ∧ ‖z‖ₑ = u

theorem represents_real {x : ℝ} (hx : 0 ≤ x) : Represents (x : ℂ) (ENNReal.ofReal x) := by
  simp [Represents,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hx]

theorem represents_zero : Represents 0 0 := by simp [Represents]

theorem Represents.mul {c z : ℂ} {x y : ℝ≥0∞} (h : Represents c x) (g : Represents z y) :
    Represents (c*z) (x*y) := by
  constructor
  · rw [norm_mul,Complex.ofReal_mul]
    exact congrArg₂ (· * ·) h.1 g.1
  · rw [enorm_mul,h.2,g.2]

theorem Represents.integral {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ} {g : X → ℝ≥0∞}
    (hi : Integrable f ν) (h : ∀ᵐ v ∂ν, Represents (f v) (g v)) :
    Represents (∫ v, f v ∂ν) (∫⁻ v, g v ∂ν) := by
  have he : f =ᵐ[ν] fun v => (‖f v‖ : ℂ) := h.mono fun _ hv => hv.1
  have he' : g =ᵐ[ν] fun v => ENNReal.ofReal ‖f v‖ := h.mono fun v hv => by
    simp only [ofReal_norm,hv.2]
  rw [integral_congr_ae he,integral_complex_ofReal,lintegral_congr_ae he',
    ← ofReal_integral_eq_lintegral_ofReal hi.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  exact represents_real (integral_nonneg fun _ => norm_nonneg _)

theorem represents_step {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    {g : Lp ℂ 2 stripMeasure} {F : ℝ × ℝ → ℝ≥0∞} (hf : Measurable F)
    (h : ∀ᵐ p ∂stripMeasure, Represents (g p) (F p)) :
    ∀ᵐ p ∂stripMeasure, ∀ᵐ v ∂ν, Represents (stripValue g p v) (stripStep F p v) := by
  classical
  let B := {p | ¬ Represents (g p) (F p)}
  have hg := (Lp.stronglyMeasurable g).measurable
  have hb : MeasurableSet B := (MeasurableSet.inter
    (measurableSet_eq_fun hg (by fun_prop)) (measurableSet_eq_fun hg.enorm hf)).compl
  let f := B.indicator (fun _ => (1:ℂ))
  have he : f =ᵐ[stripMeasure] fun _ => 0 := h.mono fun p hp =>
    Set.indicator_of_notMem (s:=B) (not_not.mpr hp) _
  have ht (p) (hp : f p = 0) : Represents (g p) (F p) := by
    by_contra hn
    rw [show f p = 1 from Set.indicator_of_mem (s:=B) hn _] at hp
    exact one_ne_zero hp
  filter_upwards [stripValue_congr (ae_iff.mp hν) (measurable_const.indicator hb)
    measurable_const he] with p hp
  filter_upwards [hν,hp] with v hv h'
  have hl := hv.1
  have hr := sub_pos.mpr hv.2
  rcases lt_trichotomy p.1 v with h|h|h
  · simp only [stripValue,h,not_lt.mpr h.le,ite_true,ite_false,add_zero,mul_zero] at h'
    simp only [stripValue,stripStep,h,not_lt.mpr h.le,ite_true,ite_false,add_zero]
    exact (represents_real (by positivity)).mul (ht _ ((mul_eq_zero.mp h').resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))))
  · simp only [stripValue,stripStep,h,lt_self_iff_false,ite_false,add_zero]
    exact represents_zero
  · simp only [stripValue,h,not_lt.mpr h.le,ite_true,ite_false,zero_add,mul_zero] at h'
    simp only [stripValue,stripStep,h,not_lt.mpr h.le,ite_true,ite_false,zero_add]
    exact (represents_real (by positivity)).mul (ht _ ((mul_eq_zero.mp h').resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))))

theorem strip_iterate {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∀ᵐ p ∂stripMeasure, Represents (((stripOp ν)^n) gapSeed p) (gapLift (pairDepth ν n) p) := by
  induction n with
  | zero =>
    have hx : ∀ᵐ p ∂stripMeasure, p.1 ∈ Set.Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae ae_unit_mem
    filter_upwards [coeFn_gapSeed,hx] with p hp hx
    simp only [pow_zero,one_apply_eq_self,hp,seedFun,gapLift,pairDepth,mul_one]
    by_cases hn : p.1 + Real.exp (-p.2) < 1
    · have hs : 0 < p.2 := by
        have := Real.exp_lt_one_iff.mp (show Real.exp (-p.2) < 1 by linarith [hx.1])
        linarith
      simp only [hn,hs,and_self,ite_true]
      exact represents_real (by positivity)
    · simp only [hn,and_false,ite_false]
      exact represents_zero
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    obtain ⟨hi,he⟩ := stripOp_spec (ae_iff.mp hν) (((stripOp ν)^n) gapSeed)
    filter_upwards [hi,he,represents_step hν (measurable_gapLift (measurable_pairDepth ν n)) ih]
      with p hp he hs
    rw [he,gapLift_succ hν]
    exact Represents.integral hp hs

theorem strip_overlap {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1) (m n : ℕ) :
    Represents (inner ℂ (((stripOp ν)^m) gapSeed) (((stripOp ν)^n) gapSeed))
      (pairOverlap ν m n) := by
  rw [L2.inner_def,lifted_overlap]
  refine Represents.integral (L2.integrable_inner _ _) ?_
  filter_upwards [strip_iterate hν m,strip_iterate hν n] with p hp hq
  have hc {z : ℂ} {u} (h : Represents z u) : starRingEnd ℂ z = z := by
    conv_lhs => rw [h.1]
    rw [Complex.conj_ofReal,← h.1]
  rw [RCLike.inner_apply',hc hp]
  exact hp.mul hq

end SpectralPhaseTransitionGeneralizedHermiteLaw
