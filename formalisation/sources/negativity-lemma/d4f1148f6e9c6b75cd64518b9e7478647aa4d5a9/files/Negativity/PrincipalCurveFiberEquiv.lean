import Negativity.RationalMapZeroFiberCriterion

/-! The positive and negative support of a rational function's order on a
normal proper curve are exactly the two geometric fibers of its glued map. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

def positiveOrderEquivZeroFiber
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    {x : C // 0 < C.ord h x} ≃
      {x : rationalRegularLocus C h //
        (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
          (projectiveZeroPoint k : projectiveLine k)} := by
  refine {
    toFun := fun x => ⟨⟨x.1,
      mem_rationalRegularLocus_of_ord_pos C hC hnormal h hh x.1 x.2⟩, ?_⟩
    invFun := fun x => ⟨x.1.1, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · exact (rationalMap_zeroFiber_iff_ord_pos
      C hC hnormal sC h hh hdom _).mpr x.2
  · exact (rationalMap_zeroFiber_iff_ord_pos
      C hC hnormal sC h hh hdom x.1).mp x.2
  · intro x; apply Subtype.ext; rfl
  · intro x; apply Subtype.ext; apply Subtype.ext; rfl

def negativeOrderEquivInfinityFiber
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    {x : C // C.ord h x < 0} ≃
      {x : rationalRegularLocus C h⁻¹ //
        (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
          (projectiveInfinityPoint k : projectiveLine k)} := by
  refine {
    toFun := fun x => ⟨⟨x.1,
      mem_inverseRegularLocus_of_ord_neg C hC hnormal h hh x.1 x.2⟩, ?_⟩
    invFun := fun x => ⟨x.1.1, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · exact (rationalMap_infinityFiber_iff_ord_neg
      C hC hnormal sC h hh hdom _).mpr x.2
  · exact (rationalMap_infinityFiber_iff_ord_neg
      C hC hnormal sC h hh hdom x.1).mp x.2
  · intro x; apply Subtype.ext; rfl
  · intro x; apply Subtype.ext; apply Subtype.ext; rfl

end Negativity
