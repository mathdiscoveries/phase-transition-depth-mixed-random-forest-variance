/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.PairStep

/-!
# Two-coordinate change of variables for a deterministic cut
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-- Pullback on a square, with both inverse Jacobian factors. -/
noncomputable def squareBranch (b l : ℝ) (f : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if p.1 ∈ Set.Ioo b (b+l) then ENNReal.ofReal l⁻¹ *
    (if p.2 ∈ Set.Ioo b (b+l) then ENNReal.ofReal l⁻¹ *
      f ((p.1-b)/l,(p.2-b)/l) else 0) else 0

theorem measurable_squareBranch (b l : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (squareBranch b l f) := by
  unfold squareBranch
  exact Measurable.ite (measurable_fst measurableSet_Ioo) (measurable_const.mul
    (Measurable.ite (measurable_snd measurableSet_Ioo) (measurable_const.mul
      (hf.comp (by fun_prop))) measurable_const)) measurable_const

theorem square_integral {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hbl : b+l ≤ 1)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, squareBranch b l f p ∂unitMeasure.prod unitMeasure) =
      ∫⁻ p, f p ∂unitMeasure.prod unitMeasure := by
  rw [lintegral_prod _ (measurable_squareBranch b l hf).aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  apply lintegral_branch hb hl hbl
  intro x _
  by_cases hx : x ∈ Set.Ioo b (b+l)
  · simp only [squareBranch,ite_eq_left hx]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_branch hb hl hbl (fun y => f ((x-b)/l,y)) (fun _ _ => rfl)
  · simp [squareBranch,hx]

theorem ae_square_mem :
    ∀ᵐ p ∂unitMeasure.prod unitMeasure, p.1 ∈ Set.Ioo (0:ℝ) 1 ∧ p.2 ∈ Set.Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae ae_unit_mem).and
    (Measure.quasiMeasurePreserving_snd.ae ae_unit_mem)

theorem square_sum {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (c e : ℝ≥0∞) {g : ℝ × ℝ → ℝ≥0∞}
    (he : ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, g (x,y) =
      c * squareBranch 0 a f (x,y) + e * squareBranch a (1-a) f (x,y)) :
    ∫⁻ p, g p ∂unitMeasure.prod unitMeasure =
      (c+e) * ∫⁻ p, f p ∂unitMeasure.prod unitMeasure := by
  have h : g =ᵐ[unitMeasure.prod unitMeasure] fun p =>
      c * squareBranch 0 a f p + e * squareBranch a (1-a) f p :=
    ae_square_mem.mono fun p hp => he p.1 hp.1 p.2 hp.2
  rw [lintegral_congr_ae h,lintegral_add_left (show Measurable (fun p =>
    c * squareBranch 0 a f p) from measurable_const.mul (measurable_squareBranch _ _ hf)),
    lintegral_const_mul _ (measurable_squareBranch _ _ hf),
    lintegral_const_mul _ (measurable_squareBranch _ _ hf),
    square_integral le_rfl ha.1 (by linarith [ha.2]) hf,
    square_integral ha.1.le (sub_pos.mpr ha.2) (by linarith) hf,add_mul]

end SpectralPhaseTransitionGeneralizedHermiteLaw
