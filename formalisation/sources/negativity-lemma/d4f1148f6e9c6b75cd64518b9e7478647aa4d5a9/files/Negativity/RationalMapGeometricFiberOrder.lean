import Negativity.ProjectiveGeometricFiberSum
import Negativity.ProjectiveLocalFiberLength

/-! Local multiplicities of the actual geometric zero and infinity fibers
of a rational-function map on a normal proper integral curve. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

theorem rationalMap_zeroFiber_geometric_length_eq_order
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k))
    (x : {x : rationalRegularLocus C h //
      (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
        (projectiveZeroPoint k : projectiveLine k)}) :
    let U := rationalRegularLocus C h
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    letI : IsFinite f :=
      rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
    letI : Algebra Γ(projectiveLine k, T) Γ(C, U) :=
      (f.appLE T U (by
        rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus])).hom.toAlgebra
    let hU : IsAffineOpen U := by
      change IsAffineOpen (rationalRegularLocus C h)
      rw [← rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
        C hC hnormal sC h hh]
      exact finiteMap_projectiveChart_preimage_affine f 0
    let q := (hU.primeIdealOf x.1).asIdeal
    ∃ n : ℕ,
      Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸
          (projectiveZeroIdeal k).map
            (algebraMap Γ(projectiveLine k, T) (Localization.AtPrime q))) = n ∧
      C.ord h x.1 = n := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let U := rationalRegularLocus C h
  have hU : IsAffineOpen U := by
    change IsAffineOpen (rationalRegularLocus C h)
    rw [← rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
      C hC hnormal sC h hh]
    exact finiteMap_projectiveChart_preimage_affine f 0
  have hx : coheight (x.1 : C) = 1 :=
    coheight_eq_one_of_projectiveZeroFiber hC f hdom x.1 x.2
  exact rationalMap_zeroFiber_length_eq_order_atPoint
    C hC hnormal sC h hh hU x.1 hx

theorem rationalMap_infinityFiber_geometric_length_eq_order
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k))
    (x : {x : rationalRegularLocus C h⁻¹ //
      (rationalFunctionProjectiveMap C hC hnormal sC h hh) x.1 =
        (projectiveInfinityPoint k : projectiveLine k)}) :
    let V := rationalRegularLocus C h⁻¹
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    letI : IsFinite f :=
      rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
    letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
      (f.appLE T V (by
        rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus])).hom.toAlgebra
    let hV : IsAffineOpen V := by
      change IsAffineOpen (rationalRegularLocus C h⁻¹)
      rw [← rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
        C hC hnormal sC h hh]
      exact finiteMap_projectiveChart_preimage_affine f 1
    let q := (hV.primeIdealOf x.1).asIdeal
    ∃ n : ℕ,
      Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸
          (projectiveInfinityIdeal k).map
            (algebraMap Γ(projectiveLine k, T) (Localization.AtPrime q))) = n ∧
      C.ord h⁻¹ x.1 = n := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let V := rationalRegularLocus C h⁻¹
  have hV : IsAffineOpen V := by
    change IsAffineOpen (rationalRegularLocus C h⁻¹)
    rw [← rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
      C hC hnormal sC h hh]
    exact finiteMap_projectiveChart_preimage_affine f 1
  have hx : coheight (x.1 : C) = 1 :=
    coheight_eq_one_of_projectiveInfinityFiber hC f hdom x.1 x.2
  exact rationalMap_infinityFiber_length_eq_order_atPoint
    C hC hnormal sC h hh hV x.1 hx

end Negativity
