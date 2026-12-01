import Negativity.BaseRingHomNaturality

/-! The two chart scalar maps of the glued rational-function morphism
agree with the originally specified base-field structure of the curve. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

theorem rationalFunctionProjectiveMap_firstChart_baseRingHom
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    let U := rationalRegularLocus C h
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    (f.appLE T U (by
      rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus])).hom.comp
      ((firstProjectiveChartSectionRingEquiv k).symm.toRingHom.comp
        Polynomial.C) =
      U.topIso.hom.hom.comp (baseRingHomOnOpen sC U) := by
  let U := rationalRegularLocus C h
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  have e : U ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus]
  have hb := firstProjectiveChart_constant_appLE_eq_base f U e
  rw [rationalFunctionProjectiveMap_over_base C hC hnormal sC h hh] at hb
  exact hb

theorem rationalFunctionProjectiveMap_secondChart_baseRingHom
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    let V := rationalRegularLocus C h⁻¹
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    (f.appLE T V (by
      rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus])).hom.comp
      ((secondProjectiveChartSectionRingEquiv k).symm.toRingHom.comp
        Polynomial.C) =
      V.topIso.hom.hom.comp (baseRingHomOnOpen sC V) := by
  let V := rationalRegularLocus C h⁻¹
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  have e : V ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus]
  have hb := secondProjectiveChart_constant_appLE_eq_base f V e
  rw [rationalFunctionProjectiveMap_over_base C hC hnormal sC h hh] at hb
  exact hb

end Negativity
