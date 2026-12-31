/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Gaussian white noise exists

Every complete real inner product space carries a family `W` with the property `IsWhiteNoise`.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

section

variable {ι : Type u}

/-- Independent standard Gaussian variables, one for each index. -/
noncomputable def gaussSpace (ι : Type u) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gaussSpace ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ι => gaussianReal 0 1))

theorem gauss_eval_law (i : ι) : HasLaw (fun ω : ι → ℝ => ω i) (gaussianReal 0 1) (gaussSpace ι) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := Measure.infinitePi_map_eval _ i

theorem gauss_eval_indep : iIndepFun (fun i (ω : ι → ℝ) => ω i) (gaussSpace ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x) (by fun_prop)

theorem gauss_eval_memLp (i : ι) : MemLp (fun ω : ι → ℝ => ω i) 2 (gaussSpace ι) := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  rw [← (gauss_eval_law i).map_eq] at h
  exact (memLp_map_measure_iff h.aestronglyMeasurable (gauss_eval_law i).aemeasurable).1 h

/-- The coordinate variables as vectors of `L²`. -/
noncomputable def gaussVec (i : ι) : Lp ℝ 2 (gaussSpace ι) := (gauss_eval_memLp i).toLp _

theorem gaussVec_orthonormal : Orthonormal ℝ (gaussVec (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have h1 : inner ℝ (gaussVec i) (gaussVec j) = ∫ ω, ω i * ω j ∂gaussSpace ι := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(gauss_eval_memLp i).coeFn_toLp, (gauss_eval_memLp j).coeFn_toLp] with ω hi hj
    simp only [gaussVec]
    rw [hi, hj]
    simp [mul_comm]
  have hmean : ∀ k : ι, ∫ ω, ω k ∂gaussSpace ι = 0 := fun k => by
    have := (gauss_eval_law k).integral_eq
    rw [this, integral_id_gaussianReal]
  rw [h1]
  split_ifs with hij
  · subst hij
    have h2 : Var[fun ω : ι → ℝ => ω i; gaussSpace ι] = 1 := by
      rw [(gauss_eval_law i).variance_eq]; simp
    rw [variance_eq_sub (gauss_eval_memLp i), hmean i] at h2
    simpa [sq] using h2
  · have := IndepFun.integral_fun_mul_eq_mul_integral (gauss_eval_indep.indepFun hij)
      (gauss_eval_memLp i).aestronglyMeasurable (gauss_eval_memLp j).aestronglyMeasurable
    rw [this, hmean i, zero_mul]

end

/-- The characteristic function of the law of an `L²` variable depends continuously on the variable. -/
theorem continuous_charFun_Lp {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ) : Continuous fun f : Lp ℝ 2 P => ∫ ω, Complex.exp (t * f ω * Complex.I) ∂P := by
  have hint : ∀ f : Lp ℝ 2 P, Integrable (fun ω => Complex.exp (t * f ω * Complex.I)) P := fun f => by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · have := (Lp.stronglyMeasurable f).measurable
      exact (by fun_prop : Measurable fun ω => Complex.exp (t * f ω * Complex.I)).aestronglyMeasurable
    · have := Complex.norm_exp_ofReal_mul_I (t * f ω)
      push_cast at this
      exact this.le
  have hL : LipschitzWith (Real.toNNReal |t|) fun f : Lp ℝ 2 P =>
      ∫ ω, Complex.exp (t * f ω * Complex.I) ∂P := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [dist_eq_norm, ← integral_sub (hint f) (hint g), Real.coe_toNNReal _ (abs_nonneg t)]
    have hfg : MemLp (fun ω => f ω - g ω) 2 P := (Lp.memLp f).sub (Lp.memLp g)
    calc ‖∫ ω, (Complex.exp (t * f ω * Complex.I) - Complex.exp (t * g ω * Complex.I)) ∂P‖
        ≤ ∫ ω, |t| * ‖f ω - g ω‖ ∂P := by
          refine norm_integral_le_of_norm_le ((hfg.integrable one_le_two).norm.const_mul _)
            (Eventually.of_forall fun ω => ?_)
          have h1 : Complex.exp (t * f ω * Complex.I) - Complex.exp (t * g ω * Complex.I) =
              Complex.exp (t * g ω * Complex.I) *
                (Complex.exp (Complex.I * ((t * (f ω - g ω) : ℝ) : ℂ)) - 1) := by
            rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
          have h2 := Complex.norm_exp_ofReal_mul_I (t * g ω)
          push_cast at h2
          rw [h1, norm_mul, h2, one_mul]
          refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      _ = |t| * ∫ ω, ‖f ω - g ω‖ ∂P := integral_const_mul _ _
      _ ≤ |t| * dist f g := by
          gcongr
          have h3 : eLpNorm (fun ω => f ω - g ω) 1 P ≤ eLpNorm (fun ω => f ω - g ω) 2 P :=
            eLpNorm_le_eLpNorm_of_exponent_le one_le_two
          rw [Lp.dist_def, integral_norm_eq_lintegral_enorm hfg.aestronglyMeasurable,
            ← eLpNorm_one_eq_lintegral_enorm hfg.aestronglyMeasurable]
          exact ENNReal.toReal_mono hfg.ne h3
  exact hL.continuous

theorem exists_whiteNoise (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : E → Ω → ℝ), IsWhiteNoise P W := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  let J : lp (fun _ : w => ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 (gaussSpace w) :=
    (gaussVec_orthonormal (ι := w)).orthogonalFamily.linearIsometry
  let Φ : E →ₗᵢ[ℝ] Lp ℝ 2 (gaussSpace w) := J.comp b.repr.toLinearIsometry
  have hΦb : ∀ i, Φ (b i) = gaussVec i := fun i => by
    change J (b.repr (b i)) = _
    rw [b.repr_self]
    have := (gaussVec_orthonormal (ι := w)).orthogonalFamily.linearIsometry_apply_single (i := i) (1 : ℝ)
    refine this.trans ?_
    simp
  refine ⟨w → ℝ, inferInstance, gaussSpace w, inferInstance, fun h => Φ h, fun h => ?_, fun a c h h' => ?_⟩
  · have hmeas : ∀ h, AEMeasurable (Φ h) (gaussSpace w) := fun h =>
      (Lp.stronglyMeasurable (Φ h)).measurable.aemeasurable
    refine ⟨hmeas h, ?_⟩
    have : IsProbabilityMeasure ((gaussSpace w).map (Φ h)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas h)).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_gaussianReal, charFun_apply_real, integral_map (hmeas h) (by fun_prop)]
    -- both sides are continuous in `h` and agree on finite combinations of basis vectors
    have hclosed : IsClosed {h : E | ∫ ω, Complex.exp (t * Φ h ω * Complex.I) ∂gaussSpace w =
        Complex.exp (-((‖h‖ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))} := by
      refine isClosed_eq ((continuous_charFun_Lp _ t).comp Φ.continuous) ?_
      fun_prop
    have hspan : (Submodule.span ℝ (Set.range b) : Set E) ⊆
        {h : E | ∫ ω, Complex.exp (t * Φ h ω * Complex.I) ∂gaussSpace w =
          Complex.exp (-((‖h‖ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))} := by
      intro x hx
      obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
      have hnorm : ‖c.sum fun i a => a • b i‖ ^ 2 = ∑ i ∈ c.support, c i ^ 2 := by
        have := b.orthonormal.inner_sum c c c.support
        rw [Finsupp.sum, ← real_inner_self_eq_norm_sq, this]
        simp [sq]
      have hlaw : HasLaw (fun ω : w → ℝ => ∑ i ∈ c.support, c i * ω i)
          (gaussianReal 0 (∑ i ∈ c.support, (‖c i‖₊ ^ 2))) (gaussSpace w) := by
        have hsm : Measurable fun ω : w → ℝ => ∑ i ∈ c.support, c i * ω i :=
          Finset.measurable_sum _ fun i _ =>
            (measurable_pi_apply (X := fun _ : w => ℝ) i).const_mul (c i)
        refine ⟨hsm.aemeasurable, ?_⟩
        refine Measure.ext_of_charFun (funext fun s => ?_)
        rw [charFun_apply_real, integral_map hsm.aemeasurable (by fun_prop), charFun_gaussianReal]
        have hprod : ∀ ω : w → ℝ, Complex.exp (s * ((∑ i ∈ c.support, c i * ω i : ℝ) : ℂ) * Complex.I) =
            ∏ i ∈ c.support, Complex.exp (s * ((c i * ω i : ℝ) : ℂ) * Complex.I) := fun ω => by
          rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [hprod]
        have hsplit : (∫ ω : w → ℝ, ∏ i ∈ c.support, Complex.exp (s * ((c i * ω i : ℝ) : ℂ) * Complex.I)
            ∂gaussSpace w) = ∏ i ∈ c.support, ∫ y : ℝ, Complex.exp (s * ((c i * y : ℝ) : ℂ) * Complex.I)
              ∂gaussianReal 0 1 := by
          have hind := (gauss_eval_indep (ι := w)).precomp
            (g := fun i : c.support => (i : w)) Subtype.val_injective
          have hind' := hind.comp (fun i y => Complex.exp (s * ((c i * y : ℝ) : ℂ) * Complex.I))
            (fun i => by fun_prop)
          have h5 := hind'.integral_fun_prod_eq_prod_integral
            (fun i => (by fun_prop : Measurable fun ω : w → ℝ =>
              Complex.exp (s * ((c i * ω i : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable)
          rw [← Finset.prod_coe_sort c.support]
          simp_rw [← Finset.prod_coe_sort c.support fun i =>
            Complex.exp (s * ((c i * _ : ℝ) : ℂ) * Complex.I)]
          refine h5.trans (Finset.prod_congr rfl fun i _ => ?_)
          have h6 := (gauss_eval_law (i : w)).integral_comp
            (f := fun y : ℝ => Complex.exp (s * ((c i * y : ℝ) : ℂ) * Complex.I))
            (by fun_prop)
          exact h6
        rw [hsplit]
        have hone : ∀ i, ∫ y : ℝ, Complex.exp (s * ((c i * y : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
            Complex.exp (-((c i : ℂ) ^ 2 * s ^ 2 / 2)) := fun i => by
          have := charFun_gaussianReal (μ := 0) (v := 1) (s * c i)
          rw [charFun_apply_real] at this
          rw [show (fun y : ℝ => Complex.exp (s * ((c i * y : ℝ) : ℂ) * Complex.I)) =
            fun y : ℝ => Complex.exp (((s * c i : ℝ) : ℂ) * y * Complex.I) from
              funext fun y => by push_cast; ring_nf, this]
          congr 1; push_cast; ring
        rw [Finset.prod_congr rfl fun i _ => hone i, ← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
        simp [← Complex.ofReal_pow]
      have hΦx : Φ (c.sum fun i a => a • b i) =ᵐ[gaussSpace w] fun ω => ∑ i ∈ c.support, c i * ω i := by
        rw [Finsupp.sum, map_sum]
        refine (Lp.coeFn_finsetSum _ _).trans ?_
        have : ∀ᵐ ω ∂gaussSpace w, ∀ i ∈ c.support, (Φ (c i • b i)) ω = c i * ω i := by
          rw [Finset.eventually_all]
          intro i _
          rw [map_smul, hΦb]
          filter_upwards [Lp.coeFn_smul (c i) (gaussVec i), (gauss_eval_memLp i).coeFn_toLp] with ω h1 h2
          rw [h1, Pi.smul_apply, gaussVec, h2, smul_eq_mul]
        filter_upwards [this] with ω hω
        simpa using Finset.sum_congr rfl hω
      have h3 : ∫ ω, Complex.exp (t * Φ (c.sum fun i a => a • b i) ω * Complex.I) ∂gaussSpace w =
          charFun ((gaussSpace w).map fun ω => ∑ i ∈ c.support, c i * ω i) t := by
        rw [charFun_apply_real, integral_map hlaw.aemeasurable (by fun_prop)]
        refine integral_congr_ae (hΦx.mono fun ω hω => ?_)
        simp only [hω]
      change _ = _
      rw [h3, hlaw.map_eq, charFun_gaussianReal]
      congr 1
      have hn : ((‖c.sum fun i a => a • b i‖ : ℝ) : ℂ) ^ 2 = ∑ i ∈ c.support, (c i : ℂ) ^ 2 := by
        exact_mod_cast hnorm
      rw [hn]
      push_cast
      simp [← Complex.ofReal_pow]
    have := hclosed.closure_subset_iff.2 hspan
    have hall : h ∈ closure (Submodule.span ℝ (Set.range b) : Set E) := by
      have := b.dense_span
      rw [← Submodule.topologicalClosure_coe, this]; trivial
    have h4 := this hall
    simp only [Set.mem_ofPred_eq] at h4
    rw [h4]
    congr 1
    push_cast
    ring
  · change (Φ (a • h + c • h') : _ → ℝ) =ᵐ[_] _
    rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (a • Φ h) (c • Φ h'), Lp.coeFn_smul a (Φ h), Lp.coeFn_smul c (Φ h')]
      with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl

end SpectralPhaseTransitionGeneralizedHermiteLaw
