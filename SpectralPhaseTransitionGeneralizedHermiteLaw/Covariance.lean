/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LogMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The covariance matrix of the tilted log length on a uniform coordinate
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

theorem selected_integral {d : ℕ} [NeZero d] (i : Fin d) {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (f : ℝ × ℝ → ℝ)
    (hf : Integrable (fun p => if p.2 = i then f p.1 else 0)
      (μ.prod (uniformOn (Set.univ : Set (Fin d))))) :
    ∫ p, (if p.2 = i then f p.1 else 0) ∂μ.prod (uniformOn (Set.univ : Set (Fin d))) =
      (∫ x, f x ∂μ) / d := by
  rw [integral_prod _ hf]
  have hi (x : ℝ × ℝ) : ∫ j : Fin d, (if j = i then f x else 0) ∂uniformOn Set.univ =
      (d : ℝ)⁻¹ * f x := by
    rw [integral_fintype (by exact Integrable.of_finite)]
    simp [Measure.real, uniformOn_univ]
  simp_rw [hi]
  rw [integral_const_mul, div_eq_inv_mul]

theorem covariance_entry {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) {d : ℕ} [NeZero d] (i j : Fin d) :
    covMatrix d ν i j = (if i = j then (varLog ν + meanLog ν ^ 2) / d else 0) -
      (meanLog ν / d) ^ 2 := by
  have := isProbabilityMeasure_tiltedLaw hν
  let μ := tiltedLaw ν
  let π := uniformOn (Set.univ : Set (Fin d))
  let f := fun p : ℝ × ℝ => -Real.log p.2
  let F := fun (i : Fin d) (p : (ℝ × ℝ) × Fin d) => if p.2 = i then f p.1 else 0
  have hm : MemLp f 2 μ := memLp_log hν
  have hF (l : Fin d) : MemLp (F l) 2 (μ.prod π) := by
    apply (hm.comp_fst π).mono
    · exact (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        (show Measurable (fun p : (ℝ × ℝ) × Fin d => f p.1) by unfold f; fun_prop) measurable_const).aestronglyMeasurable
    · filter_upwards with p
      simp only [F]
      split_ifs <;> simp
  have hmean (l : Fin d) : ∫ p, F l p ∂μ.prod π = meanLog ν / d :=
    selected_integral l f ((hF l).integrable one_le_two)
  change cov[F i, F j; μ.prod π] = _
  rw [covariance_eq_sub (hF i) (hF j), hmean, hmean, ← sq]
  by_cases hij : i = j
  · subst j
    have he : F i * F i = fun p => if p.2 = i then (f ^ 2) p.1 else 0 := by
      funext p
      simp only [F, Pi.mul_apply, Pi.pow_apply]
      split_ifs <;> simp [sq]
    have h' := (hF i).integrable_mul (hF i)
    rw [he] at h'
    rw [he, selected_integral _ _ h', ite_eq_left rfl, varLog, variance_eq_sub (memLp_log hν)]
    unfold meanLog
    rw [sub_add_cancel]
  · have he : F i * F j = 0 := by
      funext p
      simp only [F, Pi.mul_apply, Pi.zero_apply]
      split_ifs <;> simp
      grind
    rw [he, ite_eq_right hij]
    simp

/-- Matrix determinant lemma for the scalar matrix minus a constant matrix. -/
theorem det_scalar_sub_constant (d : ℕ) [NeZero d] (a b : ℝ) (ha : 0 < a) :
    (Matrix.of fun i j : Fin d => (if i = j then a else 0) - b).det =
      (a - d*b) * a^(d-1) := by
  let u := fun _ : Fin d => -b/a
  let v := fun _ : Fin d => (1:ℝ)
  have he : (Matrix.of fun i j : Fin d => (if i = j then a else 0) - b) =
      a • (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    simp [Matrix.one_apply, Matrix.mul_apply, u, v]
    split_ifs <;> field_simp <;> ring
  rw [he, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  simp only [dotProduct, v, u, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show a^d = a^(d-1) * a by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos d)]]
  field_simp
  ring

theorem covariance_det {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ) [NeZero d] :
    (covMatrix d ν).det = varLog ν / d * ((varLog ν + meanLog ν ^ 2) / d) ^ (d-1) := by
  have hp := meanLog_pos hν
  have hv : 0 ≤ varLog ν := variance_nonneg _ _
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have he : covMatrix d ν = Matrix.of fun i j =>
      (if i = j then (varLog ν + meanLog ν ^ 2) / d else 0) - (meanLog ν / d) ^ 2 :=
    Matrix.ext fun i j => covariance_entry hν i j
  rw [he, det_scalar_sub_constant _ _ _ (by positivity)]
  congr 1
  field_simp
  ring

end SpectralPhaseTransitionGeneralizedHermiteLaw
