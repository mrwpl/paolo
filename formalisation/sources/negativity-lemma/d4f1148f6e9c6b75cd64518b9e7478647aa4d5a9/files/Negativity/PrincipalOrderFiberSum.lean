import Negativity.PrincipalCurveFiberEquiv

/-! Finite order sums indexed by the positive/negative support on the
underlying curve rather than by chart fiber subtypes. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

def positiveOrderWeightedNat
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) : ℕ := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let F := {x : rationalRegularLocus C h //
    f x.1 = (projectiveZeroPoint k : projectiveLine k)}
  letI : Finite F := by
    change Finite {x : rationalRegularLocus C h //
      f x.1 = (projectiveZeroPoint k : projectiveLine k)}
    rw [← rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
      C hC hnormal sC h hh]
    exact projectiveZeroFiber_finite f
  letI : Fintype F := Fintype.ofFinite F
  let E := positiveOrderEquivZeroFiber C hC hnormal sC h hh hdom
  letI : Fintype {x : C // 0 < C.ord h x} := Fintype.ofEquiv F E.symm
  exact ∑ x : {x : C // 0 < C.ord h x},
    (C.ord h x.1).toNat * sC.residueDegree x.1

theorem positiveOrderWeightedNat_eq_zeroFiberWeightedOrder
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    positiveOrderWeightedNat C hC hnormal sC h hh hdom =
      rationalZeroFiberWeightedOrder C hC hnormal sC h hh hdom := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let F := {x : rationalRegularLocus C h //
    f x.1 = (projectiveZeroPoint k : projectiveLine k)}
  letI : Finite F := by
    change Finite {x : rationalRegularLocus C h //
      f x.1 = (projectiveZeroPoint k : projectiveLine k)}
    rw [← rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
      C hC hnormal sC h hh]
    exact projectiveZeroFiber_finite f
  letI : Fintype F := Fintype.ofFinite F
  let E := positiveOrderEquivZeroFiber C hC hnormal sC h hh hdom
  letI : Fintype {x : C // 0 < C.ord h x} := Fintype.ofEquiv F E.symm
  unfold positiveOrderWeightedNat rationalZeroFiberWeightedOrder
  apply Fintype.sum_equiv E
    (fun x : {x : C // 0 < C.ord h x} =>
      (C.ord h x.1).toNat * sC.residueDegree x.1)
    (fun x : {x : rationalRegularLocus C h //
      (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
        (projectiveZeroPoint k : projectiveLine k)} =>
      (C.ord h x.1).toNat * sC.residueDegree x.1)
  intro x
  rfl

def negativeOrderWeightedNat
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) : ℕ := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let F := {x : rationalRegularLocus C h⁻¹ //
    f x.1 = (projectiveInfinityPoint k : projectiveLine k)}
  letI : Finite F := by
    change Finite {x : rationalRegularLocus C h⁻¹ //
      f x.1 = (projectiveInfinityPoint k : projectiveLine k)}
    rw [← rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
      C hC hnormal sC h hh]
    exact projectiveInfinityFiber_finite f
  letI : Fintype F := Fintype.ofFinite F
  let E := negativeOrderEquivInfinityFiber C hC hnormal sC h hh hdom
  letI : Fintype {x : C // C.ord h x < 0} := Fintype.ofEquiv F E.symm
  exact ∑ x : {x : C // C.ord h x < 0},
    (C.ord h⁻¹ x.1).toNat * sC.residueDegree x.1

theorem negativeOrderWeightedNat_eq_infinityFiberWeightedOrder
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    negativeOrderWeightedNat C hC hnormal sC h hh hdom =
      rationalInfinityFiberWeightedOrder C hC hnormal sC h hh hdom := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let F := {x : rationalRegularLocus C h⁻¹ //
    f x.1 = (projectiveInfinityPoint k : projectiveLine k)}
  letI : Finite F := by
    change Finite {x : rationalRegularLocus C h⁻¹ //
      f x.1 = (projectiveInfinityPoint k : projectiveLine k)}
    rw [← rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
      C hC hnormal sC h hh]
    exact projectiveInfinityFiber_finite f
  letI : Fintype F := Fintype.ofFinite F
  let E := negativeOrderEquivInfinityFiber C hC hnormal sC h hh hdom
  letI : Fintype {x : C // C.ord h x < 0} := Fintype.ofEquiv F E.symm
  unfold negativeOrderWeightedNat rationalInfinityFiberWeightedOrder
  apply Fintype.sum_equiv E
    (fun x : {x : C // C.ord h x < 0} =>
      (C.ord h⁻¹ x.1).toNat * sC.residueDegree x.1)
    (fun x : {x : rationalRegularLocus C h⁻¹ //
      (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
        (projectiveInfinityPoint k : projectiveLine k)} =>
      (C.ord h⁻¹ x.1).toNat * sC.residueDegree x.1)
  intro x
  rfl

/-- The positive and negative order sums over the *curve itself* agree. -/
theorem positiveOrderWeightedNat_eq_negativeOrderWeightedNat
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    positiveOrderWeightedNat C hC hnormal sC h hh hdom =
      negativeOrderWeightedNat C hC hnormal sC h hh hdom := by
  rw [positiveOrderWeightedNat_eq_zeroFiberWeightedOrder,
    negativeOrderWeightedNat_eq_infinityFiberWeightedOrder]
  exact rationalMap_weighted_zero_order_eq_pole_order C hC hnormal sC h hh hdom

end Negativity
