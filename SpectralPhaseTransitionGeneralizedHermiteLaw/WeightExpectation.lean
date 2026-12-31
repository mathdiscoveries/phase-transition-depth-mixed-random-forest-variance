/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.LocalWeight

/-!
# Passing the one-coordinate bound to every tree level
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

variable {d : ℕ} [NeZero d] {ν : Measure ℝ} [IsProbabilityMeasure ν] {w : ℝ → ℝ} {R : ℝ}

/-- Move an estimate after refreshing one sample through a product of independent laws. -/
theorem resample_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure Y) [SFinite η]
    (u : List Bool) (F H : (List Bool → X) → Y → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) (hH : Measurable (Function.uncurry H))
    (h : ∀ᵐ ω ∂Measure.infinitePi (fun _ : List Bool => μ), ∀ᵐ x ∂η,
      ∫⁻ a, F (Function.update ω u a) x ∂μ ≤ H ω x) :
    ∀ᵐ x ∂η, (∫⁻ ω, F ω x ∂Measure.infinitePi (fun _ : List Bool => μ)) ≤
      ∫⁻ ω, H ω x ∂Measure.infinitePi (fun _ : List Bool => μ) := by
  let m := Measure.infinitePi (fun _ : List Bool => μ)
  let G := fun p : ((List Bool → X) × Y) × X => F (Function.update p.1.1 u p.2) p.1.2
  have hr := resample_law μ u
  have hG : Measurable G :=
    hF.comp ((hr.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  have he : ∀ᵐ x ∂η, ∀ᵐ ω ∂m, ∫⁻ a, F (Function.update ω u a) x ∂μ ≤ H ω x :=
    (Measure.ae_ae_comm (p := fun ω x => (∫⁻ a, F (Function.update ω u a) x ∂μ) ≤ H ω x)
      (measurableSet_le hG.lintegral_prod_right' hH)).mp h
  filter_upwards [he] with x hx
  have hf : Measurable (fun ω => F ω x) := hF.comp (measurable_prodMk_right (y:=x))
  have heq : ∫⁻ ω, F ω x ∂m =
      ∫⁻ p, F (Function.update p.1 u p.2) x ∂m.prod μ := by
    conv_lhs => unfold m; rw [← hr.map_eq,lintegral_map hf hr.measurable]
  have hp : Measurable (fun p : (List Bool → X) × X => F (Function.update p.1 u p.2) x) :=
    hf.comp hr.measurable
  rw [heq,lintegral_prod _ hp.aemeasurable]
  exact lintegral_mono_ae hx

theorem conditional_split (F H : (List Bool → Fin d × ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) (u : List Bool)
    (ω : List Bool → Fin d × ℝ) (x : Fin d → ℝ)
    (h : ∀ i, (∫⁻ v, F (Function.update ω u (i,v)) x ∂ν) ≤ H ω x) :
    ∫⁻ a, F (Function.update ω u a) x ∂nodeLaw d ν ≤ H ω x := by
  have hu : Measurable (fun a : Fin d × ℝ => Function.update ω u a) :=
    (resample_law (nodeLaw d ν) u).measurable.comp (measurable_prodMk_left (x:=ω))
  have hmx : Measurable (fun a => F (Function.update ω u a) x) :=
    hF.comp (hu.prodMk (measurable_const (a:=x)))
  rw [nodeLaw,lintegral_prod _ hmx.aemeasurable]
  exact (lintegral_mono (g := fun _ => H ω x) h).trans (by simp)

theorem pair_split (f g l : (List Bool → Fin d × ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hl : Measurable (Function.uncurry l)) (u : List Bool) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ᵐ ω ∂treeLaw d ν, ∀ᵐ x ∂cube d, ∀ i, (∫⁻ v, f (Function.update ω u (i,v)) x +
        g (Function.update ω u (i,v)) x ∂ν) ≤ c * l ω x) :
    ∀ᵐ x ∂cube d, (∫⁻ ω, f ω x ∂treeLaw d ν) + (∫⁻ ω, g ω x ∂treeLaw d ν) ≤
        c * ∫⁻ ω, l ω x ∂treeLaw d ν := by
  let F := fun ω x => f ω x + g ω x
  have hF : Measurable (Function.uncurry F) := hf.add hg
  let H := fun ω x => c * l ω x
  have hH : Measurable (Function.uncurry H) := (measurable_const (a:=c)).mul hl
  have he : ∀ᵐ ω ∂treeLaw d ν, ∀ᵐ x ∂cube d, ∫⁻ a, F (Function.update ω u a) x ∂nodeLaw d ν ≤
      H ω x := h.mono fun ω hω => hω.mono fun x hx => conditional_split F H hF u ω x hx
  filter_upwards [resample_bound (nodeLaw d ν) (cube d) u F H hF hH he] with x hx
  have hm : Measurable (fun ω => f ω x) := hf.comp (measurable_prodMk_right (y:=x))
  rw [← lintegral_add_left hm,← lintegral_const_mul' _ _ hc]
  exact hx

theorem weighted_split (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hw : Measurable w) (hw' : ∀ y, 1 ≤ w y)
    (hs : ∀ᵐ y ∂unitMeasure, ∫⁻ v, ENNReal.ofReal (weightStep w y v) ∂ν ≤
      ENNReal.ofReal R * ENNReal.ofReal (w y)) (u : List Bool) :
    ∀ᵐ x ∂cube d, (∫⁻ ω, cellWeight w ω (false::u) x ∂treeLaw d ν) +
      (∫⁻ ω, cellWeight w ω (true::u) x ∂treeLaw d ν) ≤
        ENNReal.ofReal R * ∫⁻ ω, cellWeight w ω u x ∂treeLaw d ν := by
  refine pair_split (fun ω => cellWeight w ω (false::u)) (fun ω => cellWeight w ω (true::u))
    (fun ω => cellWeight w ω u) (cellWeight_measurable hw (false::u))
    (cellWeight_measurable hw (true::u)) (cellWeight_measurable hw u) u (ENNReal.ofReal R)
    ENNReal.ofReal_ne_top ?_
  filter_upwards [validTree_ae (d:=d) hν] with ω hω
  filter_upwards [localPoint_ae hω u hs] with x hx i
  exact weights_one_coordinate hω u x i hν hw' (fun ht => hx ht i)

theorem level_weight (hν : ∀ᵐ v ∂ν, v ∈ Set.Ioo (0:ℝ) 1)
    (hw : Measurable w) (hw' : ∀ y, 1 ≤ w y)
    (hs : ∀ᵐ y ∂unitMeasure, ∫⁻ v, ENNReal.ofReal (weightStep w y v) ∂ν ≤
      ENNReal.ofReal R * ENNReal.ofReal (w y)) (D : ℕ) :
    ∀ᵐ x ∂cube d, (∑ i : Fin D → Bool, ∫⁻ ω, cellWeight w ω (List.ofFn i) x ∂treeLaw d ν) ≤
      ENNReal.ofReal R ^ D * ∏ j, ENNReal.ofReal (w (x j)) := by
  have : IsProbabilityMeasure (treeLaw d ν) := by unfold treeLaw; infer_instance
  induction D with
  | zero =>
    have he : ∀ᵐ x ∂cube d, ∀ i, x i ∈ Set.Ioo (0:ℝ) 1 :=
      ae_all_iff.mpr fun i =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => unitMeasure) i).ae ae_unit_mem
    filter_upwards [he] with x hx
    have hm (ω : List Bool → Fin d × ℝ) : x ∈ leaf ω [] := fun i _ => hx i
    simp [cellWeight, Set.indicator_of_mem (hm _), boxVol,localPoint,nodeBox]
  | succ D ih =>
    filter_upwards [ih, ae_all_iff.mpr fun i : Fin D → Bool =>
      weighted_split (d:=d) hν hw hw' hs (List.ofFn i)] with x hx hb
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (D+1) => Bool)),
      Fintype.sum_prod_type_right, pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_right hx _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_bool,add_comm]
    simpa [List.ofFn_succ,Fin.tail] using hb i

end SpectralPhaseTransitionGeneralizedHermiteLaw
