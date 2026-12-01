import Negativity.AffinePointUnitCriterion

/-! The actual zero fiber of the glued rational map is the vanishing locus
of its regular affine-chart section. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem rationalMap_zeroFiber_iff_not_isUnit_regularGerm
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k))
    (x : rationalRegularLocus C h) :
    (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
      (projectiveZeroPoint k : projectiveLine k) ↔
    ¬ IsUnit (C.presheaf.germ (rationalRegularLocus C h) x x.2
      (rationalRegularSection C h)) := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let U := rationalRegularLocus C h
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  let hU : IsAffineOpen U := by
    change IsAffineOpen (rationalRegularLocus C h)
    rw [← rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
      C hC hnormal sC h hh]
    exact finiteMap_projectiveChart_preimage_affine f 0
  let e : U ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus]
  letI : Algebra Γ(projectiveLine k, T) Γ(C, U) :=
    (f.appLE T U e).hom.toAlgebra
  let q := (hU.primeIdealOf x).asIdeal
  let p := projectiveZeroIdeal k
  have hp : (hT.primeIdealOf (projectiveZeroPoint k)).asIdeal = p :=
    projectiveZeroPoint_primeIdeal k
  have hmap : p.map (f.appLE T U e).hom =
      Ideal.span {rationalRegularSection C h} :=
    rationalFunctionProjectiveMap_zeroFiberIdeal C hC hnormal sC h hh
  have hle : p ≤ q.under Γ(projectiveLine k, T) ↔
      rationalRegularSection C h ∈ q := by
    change p ≤ q.comap (f.appLE T U e).hom ↔ _
    rw [← Ideal.map_le_iff_le_comap, hmap, Ideal.span_le]
    simp
  have hEq : q.under Γ(projectiveLine k, T) = p ↔
      p ≤ q.under Γ(projectiveLine k, T) := by
    constructor
    · intro heq
      exact heq.symm.le
    · intro h
      exact ((projectiveZeroIdeal_isMaximal k).eq_of_le
        (inferInstance : (q.under Γ(projectiveLine k, T)).IsPrime).ne_top h).symm
  have hfiber := (affineChart_under_eq_iff_fiber f T hT U hU e x
    (projectiveZeroPoint k)).symm
  rw [hp] at hfiber
  exact hfiber.trans (hEq.trans (hle.trans
    (mem_affinePointPrime_iff_not_isUnit_germ C U hU x
      (rationalRegularSection C h))))

/-- The geometric zero fiber is exactly the strictly positive order locus
inside the regular chart. -/
theorem rationalMap_zeroFiber_iff_ord_pos
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k))
    (x : rationalRegularLocus C h) :
    (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
      (projectiveZeroPoint k : projectiveLine k) ↔
    0 < C.ord h x.1 := by
  have hunit := rationalMap_zeroFiber_iff_not_isUnit_regularGerm
    C hC hnormal sC h hh hdom x
  constructor
  · intro hzero
    have hx : coheight (x.1 : C) = 1 :=
      coheight_eq_one_of_projectiveZeroFiber hC _ hdom x.1 hzero
    exact (ord_pos_iff_not_isUnit_regularGerm C hC hnormal h hh x.1 hx x.2).mpr
      (hunit.mp hzero)
  · intro hpos
    have hx : coheight (x.1 : C) = 1 := by
      by_contra hneq
      have hz := C.ord_eq_zero_of_coheight_neq_one hneq h
      omega
    exact hunit.mpr
      ((ord_pos_iff_not_isUnit_regularGerm C hC hnormal h hh x.1 hx x.2).mp hpos)

theorem rationalMap_infinityFiber_iff_not_isUnit_inverseRegularGerm
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k))
    (x : rationalRegularLocus C h⁻¹) :
    (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
      (projectiveInfinityPoint k : projectiveLine k) ↔
    ¬ IsUnit (C.presheaf.germ (rationalRegularLocus C h⁻¹) x x.2
      (rationalRegularSection C h⁻¹)) := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let U := rationalRegularLocus C h⁻¹
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  let hU : IsAffineOpen U := by
    change IsAffineOpen (rationalRegularLocus C h⁻¹)
    rw [← rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
      C hC hnormal sC h hh]
    exact finiteMap_projectiveChart_preimage_affine f 1
  let e : U ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus]
  letI : Algebra Γ(projectiveLine k, T) Γ(C, U) :=
    (f.appLE T U e).hom.toAlgebra
  let q := (hU.primeIdealOf x).asIdeal
  let p := projectiveInfinityIdeal k
  have hp : (hT.primeIdealOf (projectiveInfinityPoint k)).asIdeal = p :=
    projectiveInfinityPoint_primeIdeal k
  have hmap : p.map (f.appLE T U e).hom =
      Ideal.span {rationalRegularSection C h⁻¹} :=
    rationalFunctionProjectiveMap_infinityFiberIdeal C hC hnormal sC h hh
  have hle : p ≤ q.under Γ(projectiveLine k, T) ↔
      rationalRegularSection C h⁻¹ ∈ q := by
    change p ≤ q.comap (f.appLE T U e).hom ↔ _
    rw [← Ideal.map_le_iff_le_comap, hmap, Ideal.span_le]
    simp
  have hEq : q.under Γ(projectiveLine k, T) = p ↔
      p ≤ q.under Γ(projectiveLine k, T) := by
    constructor
    · intro heq
      exact heq.symm.le
    · intro hle'
      exact ((projectiveInfinityIdeal_isMaximal k).eq_of_le
        (inferInstance : (q.under Γ(projectiveLine k, T)).IsPrime).ne_top hle').symm
  have hfiber := (affineChart_under_eq_iff_fiber f T hT U hU e x
    (projectiveInfinityPoint k)).symm
  rw [hp] at hfiber
  exact hfiber.trans (hEq.trans (hle.trans
    (mem_affinePointPrime_iff_not_isUnit_germ C U hU x
      (rationalRegularSection C h⁻¹))))

/-- The geometric infinity fiber is exactly the strictly negative order
locus inside the reciprocal chart. -/
theorem rationalMap_infinityFiber_iff_ord_neg
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k))
    (x : rationalRegularLocus C h⁻¹) :
    (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
      (projectiveInfinityPoint k : projectiveLine k) ↔
    C.ord h x.1 < 0 := by
  have hunit := rationalMap_infinityFiber_iff_not_isUnit_inverseRegularGerm
    C hC hnormal sC h hh hdom x
  have hinv : C.ord h⁻¹ x.1 = -C.ord h x.1 := ord_inverse_eq_neg C h hh x.1
  constructor
  · intro hinfty
    have hx : coheight (x.1 : C) = 1 :=
      coheight_eq_one_of_projectiveInfinityFiber hC _ hdom x.1 hinfty
    have hpos := (ord_pos_iff_not_isUnit_regularGerm C hC hnormal h⁻¹
      (inv_ne_zero hh) x.1 hx x.2).mpr (hunit.mp hinfty)
    rw [hinv] at hpos
    omega
  · intro hneg
    have hx : coheight (x.1 : C) = 1 := by
      by_contra hneq
      have hz := C.ord_eq_zero_of_coheight_neq_one hneq h
      omega
    have hpos : 0 < C.ord h⁻¹ x.1 := by rw [hinv]; omega
    exact hunit.mpr
      ((ord_pos_iff_not_isUnit_regularGerm C hC hnormal h⁻¹
        (inv_ne_zero hh) x.1 hx x.2).mp hpos)

end Negativity
