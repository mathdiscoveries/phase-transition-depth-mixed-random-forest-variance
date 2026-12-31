/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpectralPhaseTransitionGeneralizedHermiteLaw.Main
public import SpectralPhaseTransitionGeneralizedHermiteLaw.SanityHelpers
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Congr
public import SpectralPhaseTransitionGeneralizedHermiteLaw.ForestZero
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Noise
public import SpectralPhaseTransitionGeneralizedHermiteLaw.Tilted
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Tests of the definitions and witnesses for the hypotheses

The first part evaluates every definition of `Challenge.lean` at small examples. For each definition there is
a statement that holds and a negated statement. The second part shows, for every theorem of
`Challenge.lean` with variables, that its variables and hypotheses can be chosen together.

Some tests use the end points `v = 0` and `a = 0`, which no split law charges, because the operators are
explicit there: at `v = 0` the branch operator is the identity.
-/

@[expose] public section

namespace SpectralPhaseTransitionGeneralizedHermiteLaw.Sanity

open SpectralPhaseTransitionGeneralizedHermiteLaw
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Polynomial
open scoped ENNReal NNReal Nat

/-! ## Tests of the definitions -/

/-! ### Measures, classes and operators given by their values -/

theorem unitMeasure_left_half : unitMeasure (Set.Ioo 0 (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [unitMeasure, Measure.restrict_apply measurableSet_Ioo, Set.Ioo_inter_Ioo, Real.volume_Ioo]
  norm_num

theorem unitMeasure_outside : unitMeasure (Set.Icc 2 3) ≠ 1 := by
  have h : Set.Icc (2 : ℝ) 3 ∩ Set.Ioo 0 1 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; linarith [h1.1, h2.2]
  rw [unitMeasure, Measure.restrict_apply measurableSet_Icc, h, measure_empty]
  exact zero_ne_one

theorem cube_quarter :
    cube 2 (Set.univ.pi fun _ => Set.Ioo 0 (1 / 2)) = ENNReal.ofReal (1 / 4) := by
  rw [cube, Measure.pi_pi]
  simp only [unitMeasure_left_half, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem cube_outside : cube 1 (Set.univ.pi fun _ => Set.Icc 2 3) ≠ 1 := by
  rw [cube, Measure.pi_pi]
  simpa using unitMeasure_outside

theorem classOf_one : classOf unitMeasure (fun _ => (1 : ℝ)) =ᵐ[unitMeasure] fun _ => 1 :=
  coeFn_classOf (memLp_const 1)

/-- The constant `1` is not square-integrable on `ℝ`, so its class is the default value. -/
theorem classOf_not_integrable : classOf (volume : Measure ℝ) (fun _ => (1 : ℝ)) = 0 := by
  have h : ¬ MemLp (fun _ : ℝ => (1 : ℝ)) 2 volume := by
    rw [memLp_const_iff (by norm_num) (by norm_num)]
    simp
  rw [classOf, dite_eq_right h]

theorem classOf_one_ne_zero : classOf unitMeasure (fun _ => (1 : ℝ)) ≠ 0 := by
  intro h
  have h1 := classOf_one
  rw [h] at h1
  have h2 : ∀ᵐ _x ∂unitMeasure, False := by
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 unitMeasure] with x h3 h4
    rw [h4] at h3; simp at h3
  exact h2.exists.elim fun _ h => h

theorem clmOf_double : clmOf ℝ (fun x : ℝ => 2 * x) 3 = 6 := by
  rw [clmOf_eq ((2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) fun x => by simp]
  simp; norm_num

/-- `x ↦ x + 1` is not linear, so `clmOf` does not take its values. -/
theorem clmOf_affine : clmOf ℝ (fun x : ℝ => x + 1) 0 ≠ 0 + 1 := by
  simp

/-! ### Boxes, leaves and projections -/

/-- The upper child of `[0,2]²` for the cut `V = 1/4` in the second coordinate is `[0,2] × [1/2,2]`. -/
theorem cutBox_upper : cutBox true ((1 : Fin 2), (1 / 4 : ℝ)) (fun _ => 0, fun _ => 2) =
    (![0, 1 / 2], fun _ => 2) := by
  simp only [cutBox, ite_true, Prod.mk.injEq, and_true]
  ext i; fin_cases i <;> simp
  norm_num

theorem cutBox_sides : cutBox false ((0 : Fin 1), (1 / 4 : ℝ)) (fun _ => 0, fun _ => 1) ≠
    cutBox true ((0 : Fin 1), (1 / 4 : ℝ)) (fun _ => 0, fun _ => 1) := by
  intro h
  have := congrFun (congrArg Prod.fst h) 0
  simp [cutBox] at this

/-- With every cut at the relative position `1/2`, the upper child of the lower child of `[0,1]` is
`[1/4, 1/2]`. -/
theorem nodeBox_two : nodeBox (fun _ => ((0 : Fin 1), (1 / 2 : ℝ))) [true, false] =
    (fun _ => 1 / 4, fun _ => 1 / 2) := by
  simp only [nodeBox, cutBox, ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq]
  constructor <;> ext i <;> fin_cases i <;> norm_num

theorem nodeBox_order : nodeBox (fun _ => ((0 : Fin 1), (1 / 2 : ℝ))) [false, true] ≠
    (fun _ => 1 / 4, fun _ => 1 / 2) := by
  intro h
  have := congrFun (congrArg Prod.fst h) 0
  norm_num [nodeBox, cutBox] at this

theorem mem_leaf_two : (fun _ => 3 / 8) ∈ leaf (fun _ => ((0 : Fin 1), (1 / 2 : ℝ))) [true, false] := by
  rw [leaf, nodeBox_two]
  intro i _
  constructor <;> norm_num

theorem notMem_leaf_two :
    ¬ (fun _ => 3 / 4) ∈ leaf (fun _ => ((0 : Fin 1), (1 / 2 : ℝ))) [true, false] := by
  rw [leaf, nodeBox_two]
  intro h
  have := (h 0 trivial).2
  norm_num at this

/-- The coordinate function `x ↦ x_1` on the unit interval. -/
noncomputable def coordVec : Lp ℝ 2 (cube 1) := classOf (cube 1) fun x => x 0

theorem coeFn_coordVec : coordVec =ᵐ[cube 1] fun x => x 0 := by
  refine coeFn_classOf ?_
  refine MemLp.of_bound (measurable_pi_apply 0).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_root (fun _ : List Bool => ((0 : Fin 1), (1 / 2 : ℝ)))] with x hx
  have := hx 0 trivial
  simp only [nodeBox, Set.mem_Ioo] at this
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

theorem const_mem_leafConstant (ω : List Bool → Fin 1 × ℝ) (D : ℕ) : oneVec 1 ∈ leafConstant ω D :=
  fun _ _ => ⟨1, (coeFn_oneVec 1).mono fun _ h _ => h⟩

/-- The function `x ↦ x` is not constant on the only leaf of the depth-`0` tree. -/
theorem coord_notMem_leafConstant (ω : List Bool → Fin 1 × ℝ) : ¬ coordVec ∈ leafConstant ω 0 := by
  intro h
  obtain ⟨c, hc⟩ := h [] rfl
  have h1 : ∀ᵐ x ∂cube 1, x 0 = c := by
    filter_upwards [hc, coeFn_coordVec, ae_mem_root ω] with x h1 h2 h3
    rw [← h2, h1 h3]
  have h2 : ∀ᵐ x ∂cube 1, x 0 ≠ c := by
    have h3 : (Set.univ.pi fun _ : Fin 1 => ({c} : Set ℝ)) = {x : Fin 1 → ℝ | ¬ x 0 ≠ c} := by
      ext x; simp [Set.mem_pi, Fin.forall_fin_one]
    rw [ae_iff, ← h3, cube, Measure.pi_pi]
    simp [unitMeasure]
  have h3 : ∀ᵐ _x ∂cube 1, False := by filter_upwards [h1, h2] with x h4 h5 using h5 h4
  exact h3.exists.elim fun _ h => h

/-- The projection fixes every function that is constant on each leaf. -/
theorem leafProj_fixes {d : ℕ} (ω : List Bool → Fin d × ℝ) (D : ℕ) {f : Lp ℝ 2 (cube d)}
    (hf : f ∈ leafConstant ω D) : leafProj ω D f = f :=
  Submodule.starProjection_eq_self_iff.2
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hf))

theorem leafProj_coord (ω : List Bool → Fin 1 × ℝ) : leafProj ω 0 coordVec ≠ coordVec := by
  intro h
  refine coord_notMem_leafConstant ω fun w _ => ⟨inner ℝ (oneVec 1) coordVec, ?_⟩
  have h0 : coordVec = (inner ℝ (oneVec 1) coordVec : ℝ) • oneVec 1 :=
    h.symm.trans (leafProj_zero ω coordVec)
  filter_upwards [Lp.coeFn_smul (inner ℝ (oneVec 1) coordVec : ℝ) (oneVec 1),
    coeFn_oneVec 1] with x h1 h2 _
  rw [← h0] at h1
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]

/-! ### The random tree and the forest operators -/

theorem nodeLaw_coordinate :
    nodeLaw 2 (Measure.dirac (1 / 2)) ({0} ×ˢ Set.univ) = 1 / 2 := by
  rw [nodeLaw, Measure.prod_prod, measure_univ, mul_one, uniformOn_univ]
  simp

theorem nodeLaw_not_fixed_coordinate :
    nodeLaw 2 (Measure.dirac (1 / 2)) ({0} ×ˢ Set.univ) ≠ 1 := by
  rw [nodeLaw_coordinate]
  norm_num

/-- Under the tree law the split at every node has the law `nodeLaw d ν`. -/
theorem treeLaw_node (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (w : List Bool) :
    (treeLaw d ν).map (fun ω => ω w) = nodeLaw d ν :=
  Measure.infinitePi_map_eval _ w

theorem treeLaw_no_other_cut :
    treeLaw 1 (Measure.dirac (1 / 2)) {ω | (ω []).2 = 1 / 3} ≠ 1 := by
  have h : {ω : List Bool → Fin 1 × ℝ | (ω []).2 = 1 / 3} =
      (fun ω => ω []) ⁻¹' (Set.univ ×ˢ {1 / 3}) := by ext; simp
  have h2 := Measure.map_apply (μ := treeLaw 1 (Measure.dirac (1 / 2)))
    (measurable_pi_apply (X := fun _ : List Bool => Fin 1 × ℝ) [])
    (MeasurableSet.univ.prod (measurableSet_singleton (1 / 3 : ℝ)))
  rw [h, ← h2, treeLaw_node, nodeLaw, Measure.prod_prod]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem, mul_zero]
  · exact zero_ne_one
  · simp

/-- `T_0` is the projection onto constants, so it sends `h` to its mean. -/
theorem forestOp_zero_mean (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Lp ℝ 2 (cube d)) : forestOp d ν 0 h =ᵐ[cube d] fun _ => ∫ y, h y ∂cube d :=
  forestOp_zero_apply d ν h

theorem forestOp_zero_ne (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    forestOp d ν 0 ≠ 0 := by
  intro h
  have h1 : forestOp d ν 0 (oneVec d) = oneVec d := by
    rw [forestOp_zero]
    change (inner ℝ (oneVec d) (oneVec d) : ℝ) • oneVec d = oneVec d
    rw [real_inner_self_eq_norm_sq, norm_oneVec, one_pow, one_smul]
  rw [h] at h1
  exact oneVec_ne_zero d (by simpa using h1.symm)

/-- The polynomial `P = z` shifts the depth by one. -/
theorem shiftComb_X (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] (D : ℕ) :
    shiftComb d ν D X = forestOp d ν (D + 1) := by
  simp only [shiftComb, natDegree_X, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_X_zero, coeff_X_one, one_smul]
  have h : (0 : ℝ) • forestOp d ν (D + 0) = 0 := by ext; simp
  rw [h, zero_add]

theorem shiftComb_one_ne (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    shiftComb d ν 0 1 ≠ 0 := by
  rw [shiftComb_one]; exact forestOp_zero_ne d ν

theorem forestVar_root (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    forestVar d ν 0 1 = 1 :=
  forestVar_zero_one d ν

theorem forestVar_root_ne (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    forestVar d ν 0 1 ≠ 0 := by
  rw [forestVar_zero_one]; exact one_ne_zero

theorem depthVar_root (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    depthVar d ν 0 0 1 = 1 := by
  rw [depthVar, mixMin_zero, forestVar_zero_one]

theorem depthVar_root_ne (d : ℕ) [NeZero d] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    depthVar d ν 0 0 1 ≠ 0 := by
  rw [depthVar_root]; exact one_ne_zero

/-! ### Hilbert–Schmidt norm and white noise -/

theorem hsNormSq_real (c : ℝ) : hsNormSq (c • (1 : ℝ →L[ℝ] ℝ)) = ‖c‖ₑ ^ 2 := by
  have h1 : (1 : ℝ →L[ℝ] ℝ) = (innerSL ℝ (1 : ℝ)).smulRight (1 : ℝ) := by ext; simp
  have h2 : hsNormSq (1 : ℝ →L[ℝ] ℝ) = 1 := by rw [h1]; exact hsNormSq_rankOne 1 (by simp)
  have h3 : hsNormSq (c • (1 : ℝ →L[ℝ] ℝ)) = ‖c‖ₑ ^ 2 * hsNormSq (1 : ℝ →L[ℝ] ℝ) := by
    simp only [hsNormSq, ENNReal.mul_iSup, Finset.mul_sum]
    refine iSup_congr fun s => iSup_congr fun _ => Finset.sum_congr rfl fun e _ => ?_
    rw [smul_apply, enorm_smul, mul_pow]
  rw [h3, h2, mul_one]

theorem hsNormSq_identity_line : hsNormSq (1 : ℝ →L[ℝ] ℝ) = 1 := by
  simpa using hsNormSq_real 1

/-- On the plane the squared Hilbert–Schmidt norm of the identity is not `1`, the square of its operator
norm. -/
theorem hsNormSq_identity_plane :
    hsNormSq (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 1 := by
  classical
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image b
  have hs : Orthonormal ℝ (fun e : s => (e : EuclideanSpace ℝ (Fin 2))) := by
    have h1 := b.orthonormal.toSubtypeRange
    refine h1.comp (fun e : s => ⟨e.1, by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 e.2
      exact ⟨i, hi⟩⟩) ?_
    intro x y hxy
    exact Subtype.ext (Subtype.mk.inj hxy)
  have h2 : ∑ e ∈ s, ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) e‖ₑ ^ 2 = 2 := by
    rw [Finset.sum_image fun x _ y _ h => b.toBasis.injective (by simpa using h)]
    have h3 : ∀ i, ‖b i‖ₑ = 1 := fun i => by rw [← ofReal_norm, b.orthonormal.1 i]; simp
    simp [h3]
  have h4 : (2 : ℝ≥0∞) ≤
      hsNormSq (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine h2.symm.le.trans ?_
    exact le_iSup₂ (f := fun (s : Finset (EuclideanSpace ℝ (Fin 2)))
      (_ : Orthonormal ℝ (fun e : s => (e : EuclideanSpace ℝ (Fin 2)))) =>
        ∑ e ∈ s, ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) e‖ₑ ^ 2) s hs
  intro h
  rw [h] at h4
  exact absurd h4 (by norm_num)

theorem hsInner_identity : hsInner (1 : ℝ →L[ℝ] ℝ) 1 = 1 := by
  have h1 : (1 : ℝ →L[ℝ] ℝ) + 1 = (2 : ℝ) • 1 := by rw [two_smul]
  have h2 : (1 : ℝ →L[ℝ] ℝ) - 1 = (0 : ℝ) • 1 := by simp
  rw [hsInner, h1, h2, hsNormSq_real, hsNormSq_real]
  simp [enorm_eq_nnnorm]; norm_num

theorem hsInner_opposite : hsInner (1 : ℝ →L[ℝ] ℝ) (-1) ≠ 1 := by
  have h1 : (1 : ℝ →L[ℝ] ℝ) + -1 = (0 : ℝ) • 1 := by simp
  have h2 : (1 : ℝ →L[ℝ] ℝ) - -1 = (2 : ℝ) • 1 := by rw [two_smul, sub_neg_eq_add]
  rw [hsInner, h1, h2, hsNormSq_real, hsNormSq_real]
  simp [enorm_eq_nnnorm]; norm_num

/-- Gaussian white noise exists on every `L²([0,1]^d)`. -/
theorem isWhiteNoise_exists (d : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (W : Lp ℝ 2 (cube d) → Ω → ℝ), IsWhiteNoise P W :=
  exists_whiteNoise _

/-- The zero process is not a white noise. -/
theorem zero_not_isWhiteNoise :
    ¬ IsWhiteNoise (Measure.dirac ()) fun (_ : ℝ) (_ : Unit) => (0 : ℝ) := by
  intro h
  have h1 := (h.1 1).map_eq
  rw [Measure.map_const, measure_univ, one_smul] at h1
  have h2 := congrArg (fun μ : Measure ℝ => μ {0}) h1
  have := nullSingletonClass_gaussianReal (μ := 0) (v := ‖(1 : ℝ)‖₊ ^ 2) (by simp)
  rw [measure_singleton (μ := gaussianReal 0 (‖(1 : ℝ)‖₊ ^ 2)),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _)] at h2
  exact one_ne_zero h2

/-! ### Admissible polynomials and minimizers -/

theorem X_mem_admissible : (X : ℝ[X]) ∈ admissible 1 := ⟨natDegree_X_le, by simp⟩

theorem X_notMem_admissible : ¬ (X : ℝ[X]) ∈ admissible 0 := by
  rintro ⟨h, _⟩
  simp at h

theorem X_add_one_notMem_admissible : ¬ (X + 1 : ℝ[X]) ∈ admissible 1 := by
  rintro ⟨_, h⟩
  norm_num at h

theorem isMixMinimizer_square : IsMixMinimizer (fun p => p.eval 0 ^ 2) 1 1 X :=
  ⟨X_mem_admissible, fun p _ => by simp; positivity⟩

theorem one_not_isMixMinimizer : ¬ IsMixMinimizer (fun p => p.eval 0 ^ 2) 1 1 1 := by
  intro h
  have := h.2 X X_mem_admissible
  simp at this
  norm_num at this

theorem mixMin_square : mixMin (fun p => p.eval 0 ^ 2) 1 1 = 0 := by
  refine le_antisymm ?_ (Real.sInf_nonneg ?_)
  · refine csInf_le ⟨0, ?_⟩ ⟨X, X_mem_admissible, by simp⟩
    rintro _ ⟨p, _, rfl⟩
    positivity
  · rintro _ ⟨p, _, rfl⟩
    positivity

theorem mixMin_square_constants : mixMin (fun p => p.eval 0 ^ 2) 1 0 ≠ 0 := by
  rw [mixMin_zero]; simp

/-! ### Constants and polynomials of the limit laws -/

theorem realChoose_value : realChoose (5 / 2) 2 = 15 / 8 := by
  simp [realChoose, Finset.prod_range_succ]; norm_num

theorem realChoose_ne : realChoose (1 / 2) 2 ≠ 0 := by
  norm_num [realChoose, Finset.prod_range_succ]

theorem laguerre_one : laguerre 1 0 = 1 - X := by
  simp [laguerre, realChoose, Finset.sum_range_succ]; ring

theorem laguerre_parameter : laguerre 1 1 ≠ 1 - X := by
  intro h
  have := congrArg (eval 0) h
  simp [laguerre, realChoose, Finset.sum_range_succ] at this

theorem genHermite_two : genHermite 2 0 = X ^ 2 - 1 := by
  refine Polynomial.funext fun x => ?_
  simp [genHermite, laguerre, realChoose, Finset.sum_range_succ]; ring

theorem genHermite_three : genHermite 3 1 = X ^ 3 - 5 * X := by
  refine Polynomial.funext fun x => ?_
  simp [genHermite, laguerre, realChoose, Finset.sum_range_succ]; ring

theorem genHermite_multiplicity : genHermite 2 1 ≠ X ^ 2 - 1 := by
  intro h
  have := congrArg (eval 0) h
  simp [genHermite, laguerre, realChoose, Finset.sum_range_succ] at this
  norm_num at this

theorem hermiteConst_two : hermiteConst 2 0 = 2 := by
  have h : Real.Gamma (1 + 1 / 2) = 1 / 2 * √Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h2 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  norm_num [hermiteConst] at h ⊢
  rw [h]; field_simp; norm_num

theorem hermiteConst_one_one : hermiteConst 1 1 = 3 := by
  have h : Real.Gamma (1 + 1 + 1 / 2) = 3 / 4 * √Real.pi := by
    rw [show (1 + 1 + 1 / 2 : ℝ) = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have h2 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  norm_num [hermiteConst] at h ⊢
  rw [h]; field_simp

theorem hermiteConst_ne : hermiteConst 1 1 ≠ 1 := by
  rw [hermiteConst_one_one]; norm_num

theorem rootFactor_two : rootFactor 2 = 2 - X := by
  refine Polynomial.funext fun x => ?_
  norm_num [rootFactor]

theorem rootFactor_two_ne : rootFactor 2 ≠ X := by
  rw [rootFactor_two]
  intro h
  have := congrArg (eval 0) h
  simp at this

/-- `H = z - 2` has the simple root `2`, and `(1 - 2)¹ H'(2) / 1! = -1`. -/
theorem leadValue_simple_root : leadValue 2 (X - C 2) = -1 := by
  have h : (X - C 2 : ℝ[X]).rootMultiplicity 2 = 1 := rootMultiplicity_X_sub_C_self
  rw [leadValue, h]
  simp; norm_num

theorem leadValue_ne : leadValue 2 (X : ℝ[X]) ≠ 1 := by
  have h : (X : ℝ[X]).rootMultiplicity 2 = 0 := rootMultiplicity_eq_zero (by simp)
  rw [leadValue, h]
  simp

/-- For `k = 2` and `m = 0` the polynomial `P_{2,0} = x² - 1` gives the limits `1` and `C`. -/
theorem limitCoeff_two (ν : Measure ℝ) :
    limitCoeff ν 2 0 2 = 1 ∧ limitCoeff ν 2 0 1 = 0 ∧ limitCoeff ν 2 0 0 = gapConst ν := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [limitCoeff, genHermite_two, coeff_one]

theorem limitCoeff_top_ne (ν : Measure ℝ) : limitCoeff ν 2 0 2 ≠ 0 := by
  rw [(limitCoeff_two ν).1]; exact one_ne_zero

theorem dimConst_one : dimConst 1 = 1 := by simp [dimConst]

theorem dimConst_two : dimConst 2 ≠ 1 := by
  have h : dimConst 2 = 2 / √(4 * Real.pi) := by
    rw [dimConst, Real.sqrt_eq_rpow]; norm_num
  rw [h]
  intro h1
  have h2 : √(4 * Real.pi) = 2 := by
    have : √(4 * Real.pi) ≠ 0 := by positivity
    field_simp at h1; linarith
  have h3 := Real.sq_sqrt (show 0 ≤ 4 * Real.pi by positivity)
  rw [h2] at h3
  linarith [Real.two_le_pi]

theorem legendrePoly_one : legendrePoly 1 = X := by
  refine Polynomial.funext fun x => ?_
  simp [legendrePoly]; ring

theorem legendrePoly_two : legendrePoly 2 = C (1 / 2) * (3 * X ^ 2 - 1) := by
  refine Polynomial.funext fun x => ?_
  simp [legendrePoly, derivative_pow, Function.iterate_succ]
  ring

theorem legendrePoly_two_ne : (legendrePoly 2).eval 3 ≠ 3 ^ 2 := by
  rw [legendrePoly_two]; simp; norm_num

/-! ### Quadratic forms on the circle -/

/-- `P(z) = z` has the mean square `R²` on the circle of radius `R`. -/
theorem circleForm_X (R : ℝ) : circleForm R (fun _ => 1) X = R ^ 2 := by
  have h : ∀ θ : ℝ, ‖aeval ((R : ℂ) * Complex.exp (θ * Complex.I)) (X : ℝ[X])‖ ^ 2 * 1 = R ^ 2 := by
    intro θ
    rw [aeval_X, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [circleForm]
  simp only [h, intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

theorem circleForm_X_ne : circleForm 2 (fun _ => 1) X ≠ 1 := by
  rw [circleForm_X]; norm_num

/-- The mean of the Poisson kernel `1 / (3 - 2√2 cos θ)` is `1`, as `c_{1,0} = P_0(3) = 1` requires. -/
theorem atomForm_one : atomForm 1 1 = 1 := by
  have h1 := (InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul (f := fun _ : ℂ => (1 : ℝ))
    (c := 0) (R := √2) (w := 1) (fun x _ => InnerProductSpace.harmonicAt_const 1)
    (by simp [Real.lt_sqrt]))
  have h2 : ∀ θ : ℝ, (poissonKernel 0 1 • fun _ : ℂ => (1 : ℝ)) (circleMap 0 √2 θ) =
      ((3 - 2 * √2 * Real.cos θ) ^ 1)⁻¹ := by
    intro θ
    have h3 : ‖circleMap 0 √2 θ‖ ^ 2 = 2 := by simp [circleMap]
    have h4 : ‖circleMap 0 √2 θ - 1‖ ^ 2 = 3 - 2 * √2 * Real.cos θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [circleMap, Complex.exp_re, Complex.exp_im]
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    simp only [Pi.smul_apply', smul_eq_mul, mul_one, poissonKernel_def, sub_zero, h3, h4]
    norm_num
  rw [Real.circleAverage] at h1
  simp only [h2] at h1
  rw [atomForm, circleForm]
  simp only [map_one, norm_one, one_pow, one_mul]
  have hp : Function.Periodic (fun θ : ℝ => ((3 - 2 * √2 * Real.cos θ) ^ 1)⁻¹) (2 * Real.pi) :=
    fun θ => by simp only [Real.cos_add_two_pi]
  have h5 := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h5
  rw [h5]
  exact h1

theorem atomForm_ne : atomForm 1 1 ≠ 2 := by
  rw [atomForm_one]; norm_num

/-! ### Transfer operators and spectra -/

/-- The lower branch: `x = 1/8 < v = 1/4` gives `v^{-1/2} h(x/v) = 2 h(1/2)`. -/
theorem branchValue_lower : branchValue 0 (fun x => (x : ℂ)) (1 / 8) (1 / 4) = 1 := by
  have hc : ((1 / 4 : ℝ) : ℂ) ^ (-(1 / 2) + Complex.I * (0 : ℝ) : ℂ) = 2 := by
    have h1 : (-(1 / 2) + Complex.I * (0 : ℝ) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_cpow (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [branchValue, ite_eq_left (by norm_num), ite_eq_right (by norm_num), hc]
  push_cast; norm_num

/-- The upper branch: `v = 3/4 < x = 7/8` gives `(1-v)^{-1/2} h((x-v)/(1-v)) = 2 h(1/2)`. -/
theorem branchValue_upper : branchValue 0 (fun x => (x : ℂ)) (7 / 8) (3 / 4) = 1 := by
  have hc : ((1 - 3 / 4 : ℝ) : ℂ) ^ (-(1 / 2) + Complex.I * (0 : ℝ) : ℂ) = 2 := by
    have h1 : (-(1 / 2) + Complex.I * (0 : ℝ) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_cpow (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [branchValue, ite_eq_right (by norm_num), ite_eq_left (by norm_num), hc]
  push_cast; norm_num

theorem branchValue_ne : branchValue 0 (fun x => (x : ℂ)) (1 / 8) (1 / 4) ≠ 0 := by
  rw [branchValue_lower]; exact one_ne_zero

/-- For `δ_{1/2}` the constant function `1` is an eigenvector with eigenvalue `√2 = A`. -/
theorem transferOp_eigenvector :
    transferOp 0 (Measure.dirac (1 / 2)) unitOne = ((√2 : ℝ) : ℂ) • unitOne :=
  transferOp_half_one

theorem transferOp_half_ne : transferOp 0 (Measure.dirac (1 / 2)) ≠ 0 := by
  intro h
  have h1 := transferOp_half_one
  rw [h, zero_apply] at h1
  rcases smul_eq_zero.1 h1.symm with h2 | h2
  · simp at h2
  · exact unitOne_ne_zero h2

theorem transferOp_zero_measure (t : ℝ) : transferOp t 0 = 0 := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  filter_upwards [(transferOp_spec (m := 0) (by simp) t h).2, Lp.coeFn_zero ℂ 2 unitMeasure]
    with x h1 h2
  rw [h1, integral_zero_measure, zero_apply, h2]; rfl

theorem unitMeasure_singularPart : unitMeasure.singularPart volume = 0 :=
  (Measure.singularPart_eq_zero _ _).2 (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem singularRadius_unit : singularRadius unitMeasure = 0 := by
  rw [singularRadius, unitMeasure_singularPart, transferOp_zero_measure, spectrum.spectralRadius_zero]

/-- The eigenvalue `√2` is a lower bound for the radius of the singular part `δ_{1/2}`. -/
theorem singularRadius_half : ENNReal.ofReal √2 ≤ singularRadius (Measure.dirac (1 / 2)) := by
  have h : ((√2 : ℝ) : ℂ) ∈ spectrum ℂ (transferOp 0 (Measure.dirac (1 / 2))) := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have h1 : (u : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure) unitOne = 0 := by
      rw [hu, sub_apply, transferOp_half_one, Algebra.algebraMap_eq_smul_one]
      exact sub_self _
    have h2 : (↑u⁻¹ * ↑u : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure) unitOne = 0 := by
      change (↑u⁻¹ : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure)
        ((u : Lp ℂ 2 unitMeasure →L[ℂ] Lp ℂ 2 unitMeasure) unitOne) = 0
      rw [h1, map_zero]
    rw [Units.inv_mul] at h2
    exact unitOne_ne_zero h2
  rw [singularRadius, half_singular, spectralRadius_eq_of_unital]
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (k : ℂ)
    (_ : k ∈ spectrum ℂ (transferOp 0 (Measure.dirac (1 / 2)))) => (‖k‖₊ : ℝ≥0∞)) _ h)
  rw [ENNReal.ofReal, ENNReal.coe_inj]
  ext
  simp [abs_of_nonneg (Real.sqrt_nonneg 2)]

theorem singularRadius_half_ne : singularRadius (Measure.dirac (1 / 2)) ≠ 0 := by
  intro h
  have := singularRadius_half
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.2 (Real.sqrt_pos.2 (by norm_num)))

theorem acMass_unit : acMass unitMeasure = 1 := by
  rw [acMass, Measure.lintegral_rnDeriv (μ := unitMeasure) (ν := volume)
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self), measure_univ]

theorem acMass_half : ¬ 0 < acMass (Measure.dirac (1 / 2)) := by
  rw [acMass, lintegral_congr_ae
    ((Measure.rnDeriv_eq_zero (Measure.dirac (1 / 2)) volume).2 (mutuallySingular_dirac _ _))]
  simp

/-- The zero operator on an infinite-dimensional space has the essential spectrum `{0}`. -/
theorem essSpectrum_zero : essSpectrum (0 : SeqSpace →L[ℂ] SeqSpace) = {0} := by
  ext z
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hz
    refine h ⟨z⁻¹ • 1, ?_, ?_⟩
    · have : (z⁻¹ • 1 * (z • 1 - 0) - 1 : SeqSpace →L[ℂ] SeqSpace) = 0 := by
        refine ContinuousLinearMap.ext fun x => ?_
        change z⁻¹ • (z • x - 0) - x = 0
        rw [sub_zero, smul_smul, inv_mul_cancel₀ hz, one_smul, sub_self]
      rw [this]; exact isCompactOperator_zero
    · have : ((z • 1 - 0) * z⁻¹ • 1 - 1 : SeqSpace →L[ℂ] SeqSpace) = 0 := by
        refine ContinuousLinearMap.ext fun x => ?_
        change z • (z⁻¹ • x) - 0 - x = 0
        rw [sub_zero, smul_smul, mul_inv_cancel₀ hz, one_smul, sub_self]
      rw [this]; exact isCompactOperator_zero
  · rintro rfl ⟨S, h, -⟩
    apply seqSpace_id
    have h1 := h.neg
    have h2 : (-⇑(S * ((0 : ℂ) • 1 - 0) - 1 : SeqSpace →L[ℂ] SeqSpace)) = id := by
      funext x
      change -(S ((0 : ℂ) • x - 0) - x) = x
      rw [zero_smul, sub_zero, map_zero, zero_sub, neg_neg]
    rwa [h2] at h1

theorem essSpectrum_zero_one : ¬ (1 : ℂ) ∈ essSpectrum (0 : SeqSpace →L[ℂ] SeqSpace) := by
  rw [essSpectrum_zero]; simp

theorem essRadius_zero : essRadius (0 : SeqSpace →L[ℂ] SeqSpace) = 0 := by
  rw [essRadius, essSpectrum_zero]; simp

theorem essRadius_one : essRadius (1 : SeqSpace →L[ℂ] SeqSpace) ≠ 0 := by
  have h : (1 : ℂ) ∈ essSpectrum (1 : SeqSpace →L[ℂ] SeqSpace) := by
    rintro ⟨S, h, -⟩
    apply seqSpace_id
    have h1 := h.neg
    have h2 : (-⇑(S * ((1 : ℂ) • 1 - 1) - 1 : SeqSpace →L[ℂ] SeqSpace)) = id := by
      funext x
      change -(S ((1 : ℂ) • x - x) - x) = x
      rw [one_smul, sub_self, map_zero, zero_sub, neg_neg]
    rwa [h2] at h1
  intro h1
  have h2 := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ essSpectrum (1 : SeqSpace →L[ℂ] SeqSpace)) =>
    (‖z‖₊ : ℝ≥0∞)) 1 h
  rw [← essRadius, h1] at h2
  simp at h2

/-! ### The tilted law, its moments and the stationary law -/

theorem growthFactor_half : growthFactor (Measure.dirac (1 / 2)) = √2 := by
  rw [growthFactor_dirac, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, sqrt_half]; ring

theorem growthFactor_half_ne : growthFactor (Measure.dirac (1 / 2)) ≠ 1 := by
  rw [growthFactor_half]
  exact (Real.lt_sqrt (by norm_num)).2 (by norm_num) |>.ne'

/-- Expectations under the tilted law of `δ_{1/2}`: the pairs `(0, 1/2)` and `(1/2, 1/2)` have probability
`1/2` each. -/
theorem tiltedLaw_half (G : ℝ × ℝ → ℝ) :
    ∫ p, G p ∂tiltedLaw (Measure.dirac (1 / 2)) = (G (0, 1 / 2) + G (1 / 2, 1 / 2)) / 2 := by
  rw [integral_tiltedLaw_dirac, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have : √(1 / 2) ≠ 0 := by positivity
  field_simp; ring

theorem tiltedLaw_half_ne : tiltedLaw (Measure.dirac (1 / 2)) ≠ Measure.dirac (0, 1 / 2) := by
  intro h
  have h1 := tiltedLaw_half fun p => p.1
  rw [h, integral_dirac] at h1
  norm_num at h1

theorem meanLog_half : meanLog (Measure.dirac (1 / 2)) = Real.log 2 := by
  rw [meanLog, tiltedLaw_half]
  simp

theorem meanLog_half_ne : meanLog (Measure.dirac (1 / 2)) ≠ 0 := by
  rw [meanLog_half]; exact (Real.log_pos (by norm_num)).ne'

theorem varLog_dirac (a : ℝ) : varLog (Measure.dirac a) =
    ∫ p, (-Real.log p.2 - meanLog (Measure.dirac a)) ^ 2 ∂tiltedLaw (Measure.dirac a) :=
  variance_eq_integral (Measurable.aemeasurable (by fun_prop))

theorem varLog_half : varLog (Measure.dirac (1 / 2)) = 0 := by
  rw [varLog_dirac, tiltedLaw_half, meanLog_half]
  simp

/-- For `δ_{1/5}` the pairs `(0, 1/5)` and `(1/5, 4/5)` have probabilities `1/3` and `2/3`. -/
theorem tiltedLaw_fifth (G : ℝ × ℝ → ℝ) :
    ∫ p, G p ∂tiltedLaw (Measure.dirac (1 / 5)) = G (0, 1 / 5) / 3 + 2 * G (1 / 5, 4 / 5) / 3 := by
  rw [integral_tiltedLaw_dirac, show (1 - 1 / 5 : ℝ) = 2 ^ 2 * (1 / 5) by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have : √(1 / 5) ≠ 0 := by positivity
  rw [show (2 ^ 2 * (1 / 5) : ℝ) = 4 / 5 by norm_num]
  field_simp; ring

theorem meanLog_fifth : meanLog (Measure.dirac (1 / 5)) =
    -Real.log (1 / 5) / 3 + 2 * -Real.log (4 / 5) / 3 := by
  rw [meanLog, tiltedLaw_fifth]

theorem varLog_fifth : varLog (Measure.dirac (1 / 5)) = 2 / 9 * Real.log 4 ^ 2 := by
  rw [varLog_dirac, tiltedLaw_fifth, meanLog_fifth, show (4 / 5 : ℝ) = 4 * (1 / 5) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  ring

theorem varLog_fifth_ne : varLog (Measure.dirac (1 / 5)) ≠ 0 := by
  rw [varLog_fifth]
  have := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
  positivity

/-- In dimension one the matrix `Σ` has the single entry `v`. -/
theorem covMatrix_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1) = 1) :
    covMatrix 1 ν 0 0 = varLog ν := by
  have := isProbabilityMeasure_tiltedLaw (ae_unit_of_prob hν)
  have h : ∀ p : (ℝ × ℝ) × Fin 1, (if p.2 = 0 then -Real.log p.1.2 else 0) = -Real.log p.1.2 :=
    fun p => ite_eq_left (Subsingleton.elim _ _)
  simp only [covMatrix, Matrix.of_apply, h]
  rw [covariance_self (Measurable.aemeasurable (by fun_prop))]
  exact (measurePreserving_fst (μ := tiltedLaw ν)
    (ν := uniformOn (Set.univ : Set (Fin 1)))).variance_fun_comp
      (f := fun p : ℝ × ℝ => -Real.log p.2) (Measurable.aemeasurable (by fun_prop))

theorem covMatrix_ne : covMatrix 1 (Measure.dirac (1 / 5)) ≠ 0 := by
  intro h
  apply varLog_fifth_ne
  rw [← covMatrix_one _ fifth_prob_unit, h]; rfl

theorem gapConst_fifth : 0 < gapConst (Measure.dirac (1 / 5)) := by
  have h1 : 0 < meanLog (Measure.dirac (1 / 5)) := by
    rw [meanLog_fifth]
    have h2 := Real.log_neg (show (0 : ℝ) < 1 / 5 by norm_num) (by norm_num)
    have h3 := Real.log_neg (show (0 : ℝ) < 4 / 5 by norm_num) (by norm_num)
    linarith
  have h2 : 0 < varLog (Measure.dirac (1 / 5)) := by
    rw [varLog_fifth]
    have := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
    positivity
  have h3 : 1 < growthFactor (Measure.dirac (1 / 5)) := by
    rw [growthFactor_dirac, show (1 - 1 / 5 : ℝ) = 2 ^ 2 * (1 / 5) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h4 : 2 / 5 < √(1 / 5) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have h4 : 0 < growthFactor (Measure.dirac (1 / 5)) - 1 := by linarith
  rw [gapConst]; positivity

theorem gapConst_fifth_ne : gapConst (Measure.dirac (1 / 5)) ≠ 0 := gapConst_fifth.ne'

/-- The uniform law is stationary for the split law `δ_{1/2}`. -/
theorem isStationary_uniform : IsStationary (Measure.dirac (1 / 2)) unitMeasure := isStationary_half

theorem unitMeasure_ne_dirac (a : ℝ) : unitMeasure ≠ Measure.dirac a := by
  intro h
  have h1 := congrArg (fun μ : Measure ℝ => μ {a}) h
  simp [unitMeasure] at h1

theorem not_isStationary_point : ¬ IsStationary (Measure.dirac (1 / 2)) (Measure.dirac 0) := fun h =>
  unitMeasure_ne_dirac 0 (stationary_unique (ae_unit_of_prob half_unit) isStationary_half h)

theorem stationaryLaw_half : stationaryLaw (Measure.dirac (1 / 2)) = unitMeasure :=
  stationaryLaw_eq (ae_unit_of_prob half_unit) isStationary_half

theorem stationaryLaw_half_ne : stationaryLaw (Measure.dirac (1 / 2)) ≠ Measure.dirac (1 / 2) := by
  rw [stationaryLaw_half]; exact unitMeasure_ne_dirac _

theorem statDensity_half : statDensity (Measure.dirac (1 / 2)) =ᵐ[unitMeasure] fun _ => 1 := by
  have h := ae_restrict_of_ae (s := Set.Ioo (0 : ℝ) 1)
    (Measure.rnDeriv_restrict_self volume (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))
  filter_upwards [h, ae_unit_mem] with x h1 h2
  rw [statDensity, stationaryLaw_half, unitMeasure, h1, Set.indicator_of_mem h2]
  rfl

theorem statDensity_half_ne : ¬ statDensity (Measure.dirac (1 / 2)) =ᵐ[unitMeasure] fun _ => 0 := by
  intro h
  have h1 : ∀ᵐ _x ∂unitMeasure, False := by
    filter_upwards [h, statDensity_half] with x h2 h3
    rw [h2] at h3; exact zero_ne_one h3
  exact h1.exists.elim fun _ h => h

theorem densitySq_half : densitySq (Measure.dirac (1 / 2)) = 1 := by
  rw [densitySq, integral_congr_ae (g := fun _ => (1 : ℝ))
    (statDensity_half.mono fun x hx => by simp only [hx, one_pow])]
  simp

theorem densitySq_half_ne : densitySq (Measure.dirac (1 / 2)) ≠ 0 := by
  rw [densitySq_half]; exact one_ne_zero

/-! ### Mixtures with a density -/

theorem isUnitDensity_one : IsUnitDensity fun _ => 1 :=
  ⟨integrable_const _, Eventually.of_forall fun _ => zero_le_one, by simp⟩

theorem not_isUnitDensity_zero : ¬ IsUnitDensity fun _ => 0 := by
  rintro ⟨_, _, h⟩
  simp at h

theorem densityLaw_one : densityLaw (fun _ => 1) = unitMeasure := by
  simp [densityLaw]

theorem densityLaw_one_ne : densityLaw (fun _ => 1) ≠ Measure.dirac (1 / 2) := by
  rw [densityLaw_one]; exact unitMeasure_ne_dirac _

/-- The atom of `(1/2) δ_{1/2} + (1/2) dv` has mass `1/2`. -/
theorem mixLaw_atom : mixLaw (1 / 2) (Measure.dirac (1 / 2)) (fun _ => 1) {1 / 2} =
    ENNReal.ofReal (1 / 2) := by
  rw [mixLaw, densityLaw_one, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp [unitMeasure]

theorem mixLaw_atom_ne : mixLaw (1 / 2) (Measure.dirac (1 / 2)) (fun _ => 1) ≠ unitMeasure := by
  intro h
  have h1 := mixLaw_atom
  rw [h] at h1
  rw [unitMeasure, Measure.restrict_apply (measurableSet_singleton _)] at h1
  have h2 := measure_mono_null (Set.inter_subset_left (s := {(1 / 2 : ℝ)}) (t := Set.Ioo 0 1))
    (measure_singleton (μ := volume) _)
  rw [h2, eq_comm, ENNReal.ofReal_eq_zero] at h1
  norm_num at h1

theorem mirrorLaw_third : mirrorLaw (1 / 3) {1 / 3} = 2⁻¹ := by
  rw [mirrorLaw, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _
    (measurableSet_singleton _), Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem (by norm_num)]
  simp

theorem mirrorLaw_third_ne : mirrorLaw (1 / 3) ≠ Measure.dirac (1 / 3) := by
  intro h
  have h1 := mirrorLaw_third
  rw [h, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at h1
  have h2 := congrArg ENNReal.toReal h1
  norm_num at h2

theorem criticalWeight_half : criticalWeight (1 / 2) (fun _ => 1) = 1 := by
  rw [criticalWeight, densityLaw_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, sqrt_half]
  have h := one_le_growthFactor (ν := unitMeasure) ae_unit_mem
  rw [show growthFactor unitMeasure + √2 - √2 / 2 - √2 / 2 = growthFactor unitMeasure by ring]
  exact div_self (by linarith)

theorem criticalWeight_quarter : criticalWeight (1 / 4) (fun _ => 1) ≠ 1 := by
  rw [criticalWeight, densityLaw_one]
  have h := one_le_growthFactor (ν := unitMeasure) ae_unit_mem
  have h1 : √(1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : √(1 - 1 / 4) < 9 / 10 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : 141 / 100 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [h1]
  intro h4
  rw [div_eq_one_iff_eq (by linarith)] at h4
  linarith

/-! ### The half-strip, the shift and the Wold profile -/

theorem ae_strip_mem : ∀ᵐ p ∂stripMeasure, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae ae_unit_mem

theorem stripMeasure_box : stripMeasure (Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 0 3) = ENNReal.ofReal (3 / 2) := by
  rw [stripMeasure, Measure.prod_prod, unitMeasure, Measure.restrict_apply measurableSet_Ioo,
    Set.Ioo_inter_Ioo, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem stripMeasure_outside : stripMeasure (Set.Icc 2 3 ×ˢ Set.Icc 0 1) ≠ 1 := by
  have h : Set.Icc (2 : ℝ) 3 ∩ Set.Ioo 0 1 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; linarith [h1.1, h2.2]
  rw [stripMeasure, Measure.prod_prod, unitMeasure, Measure.restrict_apply measurableSet_Icc, h,
    measure_empty, zero_mul]
  exact zero_ne_one

/-- The cut `v = 1/4` sends the point `(1/8, 0)` to `(1/2, log (1/4))`, with the factor `2`. -/
theorem stripValue_lower :
    stripValue (fun q => ((q.1 * Real.exp q.2 : ℝ) : ℂ)) (1 / 8, 0) (1 / 4) = 1 / 4 := by
  have h : √(1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [stripValue]
  rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num), h, zero_add,
    Real.exp_log (by norm_num)]
  push_cast; norm_num

theorem stripValue_lower_ne :
    stripValue (fun q => ((q.1 * Real.exp q.2 : ℝ) : ℂ)) (1 / 8, 0) (1 / 4) ≠ 0 := by
  rw [stripValue_lower]; norm_num

/-- At the end point `v = 0` the branch operator is the identity. -/
theorem stripOp_endpoint : stripOp (Measure.dirac 0) = 1 := by
  refine clmOf_eq _ fun g => ?_
  have h : (fun p => ∫ v, stripValue g p v ∂Measure.dirac 0) =ᵐ[stripMeasure] g := by
    filter_upwards [ae_strip_mem] with p hp
    rw [integral_dirac, stripValue, ite_eq_right (not_lt.2 hp.1.le), ite_eq_left hp.1]
    simp
  have hm := (Lp.memLp g).ae_eq h.symm
  exact Lp.ext (h.symm.trans (coeFn_classOf hm).symm)

theorem gapSeed_norm : ‖gapSeed‖ = 1 := norm_gapSeed

theorem gapSeed_ne_zero : gapSeed ≠ 0 := by
  intro h
  have := norm_gapSeed
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem stripOp_endpoint_ne : stripOp (Measure.dirac 0) ≠ 0 := by
  rw [stripOp_endpoint]
  intro h
  exact gapSeed_ne_zero (by simpa using congrArg (fun T => T gapSeed) h)

theorem shiftV_endpoint : shiftV 0 = (((√2)⁻¹ : ℝ) : ℂ) • 1 := by
  rw [shiftV, stripOp_endpoint]

theorem shiftV_endpoint_ne : shiftV 0 ≠ 0 := by
  rw [shiftV_endpoint]
  intro h
  have h1 : (((√2)⁻¹ : ℝ) : ℂ) • gapSeed = 0 := congrArg (fun T => T gapSeed) h
  exact (smul_ne_zero sqrt_two_inv_ne gapSeed_ne_zero) h1

/-- For `V_0 = 1/√2` the Wold coefficients are `(1/2) 2^{-r/2} h`. -/
theorem woldCoeff_endpoint (r : ℕ) (h : Lp ℂ 2 stripMeasure) :
    woldCoeff 0 r h = ((1 / 2 * (√2)⁻¹ ^ r : ℝ) : ℂ) • h := by
  rw [woldCoeff, shiftV_endpoint, wold_scalar]
  congr 1
  push_cast
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  push_cast; norm_num

theorem woldCoeff_endpoint_ne : woldCoeff 0 0 gapSeed ≠ 0 := by
  rw [woldCoeff_endpoint]
  exact smul_ne_zero (by norm_num) gapSeed_ne_zero

theorem woldSum_endpoint (h : Lp ℂ 2 stripMeasure) (θ : ℝ) : woldSum 0 h θ =
    (1 / 2 * (1 - (((√2)⁻¹ : ℝ) : ℂ) * Complex.exp (θ * Complex.I))⁻¹) • h := by
  have hn : ‖(((√2)⁻¹ : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_lt_one_of_one_lt₀ ((Real.lt_sqrt (by norm_num)).2 (by norm_num))
  have h1 := ((hasSum_geometric_of_norm_lt_one hn).mul_left (1 / 2)).smul_const h
  rw [woldSum, ← h1.tsum_eq]
  refine tsum_congr fun r => ?_
  rw [woldCoeff_endpoint, smul_smul]
  congr 1
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rw [show (r : ℂ) * (θ * Complex.I) = r * θ * Complex.I by ring]
  ring

theorem woldSum_zero (a θ : ℝ) : woldSum a 0 θ = 0 := by
  simp [woldSum, woldCoeff]

theorem woldSum_endpoint_ne : woldSum 0 gapSeed 0 ≠ 0 := by
  rw [woldSum_endpoint]
  refine smul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero ?_)) gapSeed_ne_zero
  have h : (√2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ ((Real.lt_sqrt (by norm_num)).2 (by norm_num))
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Ne, Complex.ofReal_eq_zero]
  linarith

/-- Without a density part (`ε = 1`) there is no scattering. -/
theorem scatterTerm_no_density (a : ℝ) (g : ℝ → ℝ) (n : ℕ) : scatterTerm a 1 g n = 0 := by
  have h : ((((1 - 1) / (√2 * 1) : ℝ) : ℂ) • stripOp (densityLaw g)) = 0 := by
    rw [sub_self, zero_div, Complex.ofReal_zero]
    exact ContinuousLinearMap.ext fun x => zero_smul ℂ _
  rw [scatterTerm, h, zero_apply]

theorem woldProfile_no_density (a : ℝ) (g : ℝ → ℝ) (θ : ℝ) :
    woldProfile a 1 g θ = woldSum a gapSeed θ := by
  simp [woldProfile, scatterTerm_no_density, woldSum_zero]

theorem woldProfile_endpoint_ne (g : ℝ → ℝ) : woldProfile 0 1 g 0 ≠ 0 := by
  rw [woldProfile_no_density]; exact woldSum_endpoint_ne

/-- With `ε = 1` at the end point `a = 0`, where `V_0 = 1/√2`, the weight `‖Φ_∞‖^{2d}` is
`2^{-d} (3 - 2√2 cos θ)^{-d}`, so the two limit forms agree up to the factor `2^{-d}`. -/
theorem superForm_endpoint (d : ℕ) (g : ℝ → ℝ) (P : ℝ[X]) :
    superForm d 0 1 g P = (1 / 2) ^ d * atomForm d P := by
  have hw : ∀ θ : ℝ, ‖woldProfile 0 1 g θ‖ ^ (2 * d) =
      (1 / 2) ^ d * ((3 - 2 * √2 * Real.cos θ) ^ d)⁻¹ := by
    intro θ
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h4 : ‖1 - (((√2)⁻¹ : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 =
        (3 - 2 * √2 * Real.cos θ) / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      have h5 : (√2)⁻¹ = √2 / 2 := by field_simp; exact h2.symm
      rw [h5]
      linear_combination (√2 ^ 2 / 4) * Real.sin_sq_add_cos_sq θ + (1 / 4) * h2
    have h6 : ‖woldProfile 0 1 g θ‖ ^ 2 = 1 / 2 * (3 - 2 * √2 * Real.cos θ)⁻¹ := by
      rw [woldProfile_no_density, woldSum_endpoint, norm_smul, norm_gapSeed, mul_one, norm_mul,
        norm_inv, mul_pow, inv_pow, h4]
      norm_num; ring
    rw [pow_mul, h6, mul_pow, inv_pow]
  rw [superForm, atomForm, circleForm, circleForm, mul_one]
  simp only [hw]
  rw [mul_left_comm ((1 / 2 : ℝ) ^ d), ← intervalIntegral.integral_const_mul ((1 / 2 : ℝ) ^ d)]
  apply congrArg ((2 * Real.pi)⁻¹ * ·)
  apply intervalIntegral.integral_congr
  intro θ _
  ring

/-- The uniform mixture of the branch operators does not annihilate `g_0`. -/
theorem stripOp_unit_gapSeed_ne : stripOp unitMeasure gapSeed ≠ 0 := by
  intro h
  have hm : unitMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unitMeasure, Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self,
      measure_empty]
  have h0 := stripOp_spec hm gapSeed
  rw [h] at h0
  have h1 : ∀ᵐ p ∂stripMeasure, ¬ p ∈ Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (3 : ℝ) 4 := by
    filter_upwards [h0.1, h0.2, Lp.coeFn_zero ℂ 2 stripMeasure, stripValue_congr hm
      (Lp.stronglyMeasurable gapSeed).measurable measurable_seedFun coeFn_gapSeed] with p h1 h2 h3 h4 hp
    obtain ⟨x, s⟩ := p
    obtain ⟨⟨hx0, hx1⟩, hs0, hs1⟩ := hp
    simp only at hx0 hx1 hs0 hs1
    have h5 : Integrable (stripValue seedFun (x, s)) unitMeasure := h1.congr h4
    have h6 : ∫ v, stripValue seedFun (x, s) v ∂unitMeasure = 0 := by
      rw [← integral_congr_ae h4, ← h2, h3]; rfl
    have h7 : ∀ v, 0 ≤ (stripValue seedFun (x, s) v).re := by
      intro v
      obtain ⟨r1, hr1, e1⟩ := seedFun_eq_ofReal (x / v, s + Real.log v)
      obtain ⟨r2, hr2, e2⟩ := seedFun_eq_ofReal ((x - v) / (1 - v), s + Real.log (1 - v))
      simp only [stripValue, e1, e2]
      rw [Complex.add_re]
      refine add_nonneg ?_ ?_
      · split_ifs
        · rw [← Complex.ofReal_mul, Complex.ofReal_re]; positivity
        · simp
      · split_ifs
        · rw [← Complex.ofReal_mul, Complex.ofReal_re]; positivity
        · simp
    have h8 : ∫ v, (stripValue seedFun (x, s) v).re ∂unitMeasure = 0 := by
      have := integral_re h5
      simpa [h6] using this
    have h9 := (integral_eq_zero_iff_of_nonneg (fun v => h7 v) h5.re).1 h8
    have h10 : ∀ᵐ v ∂unitMeasure, ¬ v ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) := by
      filter_upwards [h9] with v hv hv'
      have hv0 : 0 < v := by linarith [hv'.1]
      have he : Real.exp (-s) < 1 / 4 := by
        have h11 : (4 : ℝ) < Real.exp s := by
          have := Real.add_one_lt_exp (show s ≠ 0 by linarith); linarith
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by norm_num) h11
      have hl : -1 < Real.log v := by
        have h12 := Real.log_le_log (by norm_num) hv'.1.le
        rw [one_div, Real.log_inv] at h12
        have h13 : Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
        linarith
      have hc : 0 < s + Real.log v ∧ x / v + Real.exp (-(s + Real.log v)) < 1 := by
        refine ⟨by linarith, ?_⟩
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log v), Real.exp_log hv0, ← div_eq_mul_inv,
          ← add_div, div_lt_one hv0]
        linarith [hv'.1]
      have hv2 : (stripValue seedFun (x, s) v).re = 0 := hv
      have hxv : x < v := by linarith [hv'.1]
      rw [stripValue, ite_eq_left hxv, ite_eq_right (not_lt.2 hxv.le), add_zero, seedFun,
        ite_eq_left hc, ← Complex.ofReal_mul, Complex.ofReal_re] at hv2
      have : 0 < (√v)⁻¹ * (√2 * Real.exp (-(s + Real.log v) / 2)) := by positivity
      exact this.ne' hv2
    rw [ae_iff] at h10
    simp only [not_not] at h10
    rw [Set.ofPred_mem_eq, unitMeasure, Measure.restrict_apply measurableSet_Ioo,
      Set.Ioo_inter_Ioo, Real.volume_Ioo] at h10
    norm_num at h10
  rw [ae_iff] at h1
  simp only [not_not] at h1
  rw [Set.ofPred_mem_eq, stripMeasure, Measure.prod_prod, unitMeasure,
    Measure.restrict_apply measurableSet_Ioo, Set.Ioo_inter_Ioo, Real.volume_Ioo,
    Real.volume_Ioo] at h1
  norm_num at h1

/-- With a density part the scattering terms do not all vanish. -/
theorem scatterTerm_ne : scatterTerm 0 (1 / 2) (fun _ => 1) 0 ≠ 0 := by
  have h : densityLaw (fun _ => 1) = unitMeasure := by simp [densityLaw]
  rw [scatterTerm, h, pow_zero]
  change (((1 - 1 / 2) / (√2 * (1 / 2)) : ℝ) : ℂ) • stripOp unitMeasure gapSeed ≠ 0
  refine smul_ne_zero ?_ stripOp_unit_gapSeed_ne
  rw [Ne, Complex.ofReal_eq_zero]
  have : 0 < (1 - 1 / 2) / (√2 * (1 / 2)) := div_pos (by norm_num) (by positivity)
  exact this.ne'

theorem superForm_ne : superForm 1 0 1 (fun _ => 1) 1 ≠ 1 := by
  rw [superForm_endpoint, atomForm_one]; norm_num

/-! ### Facts used in the witnesses -/

theorem unit_prob_unit : unitMeasure (Set.Ioo 0 1) = 1 := by
  rw [unitMeasure, Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
  norm_num

theorem mixLaw_uniform (ε a : ℝ) : mixLaw ε (Measure.dirac a) (fun _ => 1) =
    ENNReal.ofReal ε • Measure.dirac a + ENNReal.ofReal (1 - ε) • unitMeasure := by
  simp [mixLaw, densityLaw]

theorem mixLaw_uniform_prob {ε : ℝ} (a : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (mixLaw ε (Measure.dirac a) (fun _ => 1)) := by
  constructor
  rw [mixLaw_uniform, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hε.1.le (by linarith [hε.2])]
  simp

/-- For `a = 1/25`, `ε = 9/10` and `g = 1` the supercritical condition `A < √2 ε` holds. -/
theorem supercritical_example :
    growthFactor (mixLaw (9 / 10) (Measure.dirac (1 / 25)) (fun _ => 1)) < √2 * (9 / 10) := by
  have hd : ∀ᵐ v ∂(Measure.dirac (1 / 25 : ℝ)), v ∈ Set.Ioo (0 : ℝ) 1 := by
    exact (mem_ae_dirac_iff measurableSet_Ioo).2 (by constructor <;> norm_num)
  have i1 := ((integrable_sqrt_left hd).add (integrable_sqrt_right hd)).smul_measure
    (c := ENNReal.ofReal (9 / 10)) ENNReal.ofReal_ne_top
  have i2 := ((integrable_sqrt_left (ν := unitMeasure) ae_unit_mem).add
    (integrable_sqrt_right ae_unit_mem)).smul_measure
    (c := ENNReal.ofReal (1 - 9 / 10)) ENNReal.ofReal_ne_top
  have h1 : growthFactor (mixLaw (9 / 10) (Measure.dirac (1 / 25)) (fun _ => 1)) =
      9 / 10 * growthFactor (Measure.dirac (1 / 25)) + 1 / 10 * growthFactor unitMeasure := by
    rw [growthFactor, mixLaw_uniform]
    refine (integral_add_measure i1 i2).trans ?_
    rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
    norm_num [growthFactor]
  have h2 : growthFactor unitMeasure ≤ √2 := growthFactor_le ae_unit_mem
  have h3 : √(1 / 25) = 1 / 5 := by
    rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : √(1 - 1 / 25) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have h5 : 141 / 100 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [h1, growthFactor_dirac, h3]
  linarith

/-! ## Every theorem of `Challenge.lean` has hypotheses that can be satisfied

Each statement below lists all variables, instances and hypotheses of one theorem, in order. The split laws
used are `δ_{1/2}`, the uniform law (which lies in the gap phase), and
`(9/10) δ_{1/25} + (1/10) dv` (which is supercritical). -/

set_option linter.unusedVariables false

theorem forest_operator_setup_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Ioo 0 1) = 1), True :=
  ⟨2, inferInstance, unitMeasure, inferInstance, unit_prob_unit, trivial⟩

theorem white_noise_variance_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Ioo 0 1) = 1) (D : ℕ) (P : ℝ[X]), True :=
  have _h := white_noise_variance.{0} 2 unitMeasure unit_prob_unit 3 X
  ⟨2, inferInstance, unitMeasure, inferInstance, unit_prob_unit, 3, X, trivial⟩

theorem transfer_operator_setup_nonvacuous :
    ∃ (m : Measure ℝ) (_ : IsFiniteMeasure m) (_ : m (Set.Ioo 0 1)ᶜ = 0), True :=
  ⟨unitMeasure, inferInstance, by
    rw [unitMeasure, Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self,
      measure_empty], trivial⟩

theorem tilted_law_setup_nonvacuous :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (_ : ν (Set.Ioo 0 1) = 1), True :=
  ⟨unitMeasure, inferInstance, unit_prob_unit, trivial⟩

theorem genHermite_characterization_nonvacuous : ∃ (k m : ℕ), True := ⟨2, 1, trivial⟩

theorem optimal_mixture_unique_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Ioo 0 1) = 1) (D k : ℕ) (H : ℝ[X]) (_ : H.eval 1 = 1), True :=
  ⟨2, inferInstance, unitMeasure, inferInstance, unit_prob_unit, 3, 2, X, by simp, trivial⟩

theorem spectral_radius_identity_nonvacuous :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (_ : ν (Set.Ioo 0 1) = 1), True :=
  ⟨unitMeasure, inferInstance, unit_prob_unit, trivial⟩

theorem unit_ac : 0 < acMass unitMeasure := by rw [acMass_unit]; exact one_pos

theorem unit_gap : singularRadius unitMeasure < ENNReal.ofReal (growthFactor unitMeasure) := by
  rw [singularRadius_unit, ENNReal.ofReal_pos]
  exact lt_of_lt_of_le one_pos (one_le_growthFactor ae_unit_mem)

theorem gap_stationary_density_nonvacuous :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (_ : ν (Set.Ioo 0 1) = 1) (_ : 0 < acMass ν)
      (_ : singularRadius ν < ENNReal.ofReal (growthFactor ν)), True :=
  ⟨unitMeasure, inferInstance, unit_prob_unit, unit_ac, unit_gap, trivial⟩

theorem gap_variance_law_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Ioo 0 1) = 1) (_ : 0 < acMass ν)
      (_ : singularRadius ν < ENNReal.ofReal (growthFactor ν))
      (k m : ℕ) (H : ℝ[X]) (_ : H.eval 1 = 1) (_ : H.rootMultiplicity (growthFactor ν) = m), True :=
  ⟨2, inferInstance, unitMeasure, inferInstance, unit_prob_unit, unit_ac, unit_gap, 2, _, 1,
    eval_one, rfl, trivial⟩

theorem gap_optimal_polynomial_limit_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Ioo 0 1) = 1) (_ : 0 < acMass ν)
      (_ : singularRadius ν < ENNReal.ofReal (growthFactor ν))
      (k m : ℕ) (H : ℝ[X]) (_ : H.eval 1 = 1) (_ : H.rootMultiplicity (growthFactor ν) = m)
      (q : ℕ → ℝ[X]) (_ : ∀ D, IsMixMinimizer (forestVar d ν D) H k (q D)), True :=
  ⟨2, inferInstance, unitMeasure, inferInstance, unit_prob_unit, unit_ac, unit_gap, 0, _, 1,
    eval_one, rfl, fun _ => 1, fun _ => isMixMinimizer_zero _ _, trivial⟩

theorem gap_fixed_weights_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Ioo 0 1) = 1) (_ : 0 < acMass ν)
      (_ : singularRadius ν < ENNReal.ofReal (growthFactor ν))
      (k m : ℕ) (H : ℝ[X]) (_ : H.eval 1 = 1) (_ : H.rootMultiplicity (growthFactor ν) = m), True :=
  gap_variance_law_nonvacuous

theorem fixed_weight_price_nonvacuous : ∃ (k : ℕ), True := ⟨2, trivial⟩

theorem gap_mixing_gain_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Ioo 0 1) = 1) (_ : 0 < acMass ν)
      (_ : singularRadius ν < ENNReal.ofReal (growthFactor ν))
      (k m : ℕ) (H : ℝ[X]) (_ : H.eval 1 = 1) (_ : H.rootMultiplicity (growthFactor ν) = m), True :=
  gap_variance_law_nonvacuous

theorem beyond_singular_mass_nonvacuous : ∃ (a : ℝ) (_ : 0 < a) (_ : a ≤ 1 / 3), True :=
  ⟨1 / 3, by norm_num, le_rfl, trivial⟩

theorem supercritical_iff_nonvacuous :
    ∃ (a ε : ℝ) (g : ℝ → ℝ) (_ : a ∈ Set.Ioo 0 1) (_ : ε ∈ Set.Ioo 0 1) (_ : IsUnitDensity g), True :=
  ⟨1 / 25, 9 / 10, fun _ => 1, by constructor <;> norm_num, by constructor <;> norm_num,
    isUnitDensity_one, trivial⟩

theorem shift_is_pure_nonvacuous : ∃ (a : ℝ) (_ : a ∈ Set.Ioo 0 1) (_ : a ≠ 1 / 2), True :=
  ⟨1 / 25, by constructor <;> norm_num, by norm_num, trivial⟩

theorem supercritical_scattering_nonvacuous :
    ∃ (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : a ∈ Set.Ioo 0 1) (_ : ε ∈ Set.Ioo 0 1) (_ : IsUnitDensity g) (_ : 1 < p)
      (_ : MemLp g p unitMeasure) (_ : ν = mixLaw ε (Measure.dirac a) g)
      (_ : growthFactor ν < √2 * ε), True :=
  ⟨1 / 25, 9 / 10, fun _ => 1, 2, _, mixLaw_uniform_prob _ (by constructor <;> norm_num),
    by constructor <;> norm_num, by constructor <;> norm_num, isUnitDensity_one, by norm_num,
    memLp_const 1, rfl, supercritical_example, trivial⟩

theorem supercritical_variance_law_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞) (ν : Measure ℝ)
      (_ : IsProbabilityMeasure ν) (_ : a ∈ Set.Ioo 0 1) (_ : ε ∈ Set.Ioo 0 1)
      (_ : IsUnitDensity g) (_ : 1 < p) (_ : MemLp g p unitMeasure)
      (_ : ν = mixLaw ε (Measure.dirac a) g) (_ : growthFactor ν < √2 * ε) (P : ℝ[X]), True :=
  ⟨2, inferInstance, 1 / 25, 9 / 10, fun _ => 1, 2, _,
    mixLaw_uniform_prob _ (by constructor <;> norm_num),
    by constructor <;> norm_num, by constructor <;> norm_num, isUnitDensity_one, by norm_num,
    memLp_const 1, rfl, supercritical_example, X, trivial⟩

theorem supercritical_collapse_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (a ε : ℝ) (g : ℝ → ℝ) (p : ℝ≥0∞) (ν : Measure ℝ)
      (_ : IsProbabilityMeasure ν) (_ : a ∈ Set.Ioo 0 1) (_ : ε ∈ Set.Ioo 0 1)
      (_ : IsUnitDensity g) (_ : 1 < p) (_ : MemLp g p unitMeasure)
      (_ : ν = mixLaw ε (Measure.dirac a) g) (_ : growthFactor ν < √2 * ε)
      (k : ℕ) (H : ℝ[X]) (_ : H.eval 1 = 1), True :=
  ⟨2, inferInstance, 1 / 25, 9 / 10, fun _ => 1, 2, _,
    mixLaw_uniform_prob _ (by constructor <;> norm_num),
    by constructor <;> norm_num, by constructor <;> norm_num, isUnitDensity_one, by norm_num,
    memLp_const 1, rfl, supercritical_example, 2, X, eval_X, trivial⟩

theorem pure_atom_variance_law_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (a : ℝ) (_ : a ∈ Set.Ioo 0 1), True :=
  ⟨2, inferInstance, 1 / 3, by constructor <;> norm_num, trivial⟩

theorem pure_atom_legendre_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (a : ℝ) (_ : a ∈ Set.Ioo 0 1), True :=
  pure_atom_variance_law_nonvacuous

theorem pure_atom_saturation_nonvacuous :
    ∃ (d : ℕ) (_ : NeZero d) (a : ℝ) (_ : a ∈ Set.Ioo 0 1), True :=
  pure_atom_variance_law_nonvacuous

theorem forest_optimal_depth_mixing_variance_synthesis_nonvacuous :
    ∃ (d k : ℕ) (_ : NeZero d) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Ioo 0 1) = 1) (H : ℝ[X]) (_ : H.eval 1 = 1), True :=
  ⟨2, 2, inferInstance, unitMeasure, inferInstance, unit_prob_unit, X, eval_X, trivial⟩

/-! Examples of the gap, supercritical and pure-atom cases of the headline theorem. -/

/-- The conditions of part 2 hold for the uniform law. -/
theorem headline_gap_case : ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ν (Set.Ioo 0 1) = 1 ∧
    0 < acMass ν ∧ singularRadius ν < ENNReal.ofReal (growthFactor ν) :=
  ⟨unitMeasure, inferInstance, unit_prob_unit, unit_ac, unit_gap⟩

/-- The conditions of part 4 hold for `(9/10) δ_{1/25} + (1/10) dv`. -/
theorem headline_supercritical_case : ∃ (a ε : ℝ) (g : ℝ → ℝ) (ν : Measure ℝ)
    (_ : IsProbabilityMeasure ν), a ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 1 ∧ IsUnitDensity g ∧
      MemLp g 2 unitMeasure ∧ ν = mixLaw ε (Measure.dirac a) g ∧ growthFactor ν < √2 * ε :=
  ⟨1 / 25, 9 / 10, fun _ => 1, _, mixLaw_uniform_prob _ (by constructor <;> norm_num),
    by constructor <;> norm_num, by constructor <;> norm_num, isUnitDensity_one, memLp_const 1, rfl,
    supercritical_example⟩

/-- The midpoint law realizes the pure-atom case at the saturation threshold in dimension two. -/
theorem headline_pure_atom_case :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (a : ℝ) (H : ℝ[X]) (d k : ℕ),
      ν (Set.Ioo 0 1) = 1 ∧ a ∈ Set.Ioo 0 1 ∧ ν = Measure.dirac a ∧ H.eval 1 = 1 ∧
      H = 1 ∧ 1 ≤ d ∧ d - 1 = k ∧ growthFactor ν = √2 :=
  ⟨Measure.dirac (1 / 2), inferInstance, 1 / 2, 1, 2, 1, half_unit, half_mem, rfl,
    eval_one, rfl, by decide, rfl, growthFactor_half⟩

end SpectralPhaseTransitionGeneralizedHermiteLaw.Sanity
