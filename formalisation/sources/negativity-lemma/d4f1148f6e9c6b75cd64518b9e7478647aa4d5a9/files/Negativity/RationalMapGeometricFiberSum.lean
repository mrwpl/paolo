import Negativity.ProjectiveFiberAppTransport
import Negativity.RationalMapGeometricFiberOrder
import Negativity.GeometricFiberOpenTransport

/-! The zero and infinity geometric fiber identity specialized to the
globally glued rational-function map. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

theorem rationalMap_geometric_zero_infinity_lengths_eq
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    letI : IsFinite f :=
      rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
    geometricZeroFiberWeightedLength f sC =
      geometricInfinityFiberWeightedLength f sC := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  exact finiteDominant_projectiveLine_geometric_zero_infinity_lengths_eq
    f hdom sC (rationalFunctionProjectiveMap_over_base C hC hnormal sC h hh)

/-- The actual finite zero-fiber sum of nonnegative orders, weighted by
structural residue degree. -/
def rationalZeroFiberWeightedOrder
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
  exact ∑ x : F, (C.ord h x.1).toNat * sC.residueDegree x.1

/-- The reciprocal fiber sum of nonnegative pole orders. -/
def rationalInfinityFiberWeightedOrder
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
  exact ∑ x : F, (C.ord h⁻¹ x.1).toNat * sC.residueDegree x.1

/-- Local zero-fiber quotient lengths on the rational regular locus. -/
def rationalZeroFiberWeightedLocalLength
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
  let U := rationalRegularLocus C h
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let hU : IsAffineOpen U := by
    change IsAffineOpen (rationalRegularLocus C h)
    rw [← rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
      C hC hnormal sC h hh]
    exact finiteMap_projectiveChart_preimage_affine f 0
  letI : Algebra Γ(projectiveLine k, T) Γ(C, U) :=
    (f.appLE T U (by
      rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus])).hom.toAlgebra
  let F := {x : U // f x.1 = (projectiveZeroPoint k : projectiveLine k)}
  letI : Finite F := by
    change Finite {x : rationalRegularLocus C h //
      f x.1 = (projectiveZeroPoint k : projectiveLine k)}
    rw [← rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
      C hC hnormal sC h hh]
    exact projectiveZeroFiber_finite f
  letI : Fintype F := Fintype.ofFinite F
  exact ∑ x : F,
    (Module.length (Localization.AtPrime (hU.primeIdealOf x.1).asIdeal)
      (Localization.AtPrime (hU.primeIdealOf x.1).asIdeal ⧸
        (projectiveZeroIdeal k).map
          (algebraMap Γ(projectiveLine k, T)
            (Localization.AtPrime (hU.primeIdealOf x.1).asIdeal)))).toNat *
      sC.residueDegree x.1

theorem rationalZeroFiberWeightedLocalLength_eq_order
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    rationalZeroFiberWeightedLocalLength C hC hnormal sC h hh hdom =
      rationalZeroFiberWeightedOrder C hC hnormal sC h hh hdom := by
  unfold rationalZeroFiberWeightedLocalLength rationalZeroFiberWeightedOrder
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨n, hlen, hord⟩ :=
    rationalMap_zeroFiber_geometric_length_eq_order
      C hC hnormal sC h hh hdom x
  rw [hlen, hord]
  rfl

/-- Local infinity-fiber quotient lengths on the reciprocal regular locus. -/
def rationalInfinityFiberWeightedLocalLength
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
  let V := rationalRegularLocus C h⁻¹
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let hV : IsAffineOpen V := by
    change IsAffineOpen (rationalRegularLocus C h⁻¹)
    rw [← rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
      C hC hnormal sC h hh]
    exact finiteMap_projectiveChart_preimage_affine f 1
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
    (f.appLE T V (by
      rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus])).hom.toAlgebra
  let F := {x : V // f x.1 = (projectiveInfinityPoint k : projectiveLine k)}
  letI : Finite F := by
    change Finite {x : rationalRegularLocus C h⁻¹ //
      f x.1 = (projectiveInfinityPoint k : projectiveLine k)}
    rw [← rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
      C hC hnormal sC h hh]
    exact projectiveInfinityFiber_finite f
  letI : Fintype F := Fintype.ofFinite F
  exact ∑ x : F,
    (Module.length (Localization.AtPrime (hV.primeIdealOf x.1).asIdeal)
      (Localization.AtPrime (hV.primeIdealOf x.1).asIdeal ⧸
        (projectiveInfinityIdeal k).map
          (algebraMap Γ(projectiveLine k, T)
            (Localization.AtPrime (hV.primeIdealOf x.1).asIdeal)))).toNat *
      sC.residueDegree x.1

theorem rationalInfinityFiberWeightedLocalLength_eq_order
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    rationalInfinityFiberWeightedLocalLength C hC hnormal sC h hh hdom =
      rationalInfinityFiberWeightedOrder C hC hnormal sC h hh hdom := by
  unfold rationalInfinityFiberWeightedLocalLength rationalInfinityFiberWeightedOrder
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨n, hlen, hord⟩ :=
    rationalMap_infinityFiber_geometric_length_eq_order
      C hC hnormal sC h hh hdom x
  rw [hlen, hord]
  rfl

theorem rationalMap_geometricZero_eq_localLength
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    letI : IsFinite f :=
      rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
    geometricZeroFiberWeightedLength f sC =
      rationalZeroFiberWeightedLocalLength C hC hnormal sC h hh hdom := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let V := f ⁻¹ᵁ T
  let U := rationalRegularLocus C h
  have hVU : V = U :=
    rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus
      C hC hnormal sC h hh
  let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 0
  let hU : IsAffineOpen U := hVU ▸ hV
  have eU : U ≤ f ⁻¹ᵁ T := by rw [← hVU]
  have hFinV : Finite {x : V // f x.1 =
      (projectiveZeroPoint k : projectiveLine k)} := projectiveZeroFiber_finite f
  have hFinU : Finite {x : U // f x.1 =
      (projectiveZeroPoint k : projectiveLine k)} := by
    rw [← hVU]
    exact hFinV
  calc
    geometricZeroFiberWeightedLength f sC =
        geometricFiberLocalLength f sC T V hV le_rfl
          (projectiveZeroPoint k) (projectiveZeroIdeal k) hFinV :=
      geometricZeroFiberWeightedLength_eq_geometricFiberLocalLength f sC
    _ = geometricFiberLocalLength f sC T U hU eU
          (projectiveZeroPoint k) (projectiveZeroIdeal k) hFinU :=
      geometricFiberLocalLength_congr_open f sC T V U hV hU le_rfl eU
        (projectiveZeroPoint k) (projectiveZeroIdeal k) hFinV hFinU hVU
    _ = rationalZeroFiberWeightedLocalLength C hC hnormal sC h hh hdom := by
      rfl

theorem rationalMap_geometricInfinity_eq_localLength
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    letI : IsFinite f :=
      rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
    geometricInfinityFiberWeightedLength f sC =
      rationalInfinityFiberWeightedLocalLength C hC hnormal sC h hh hdom := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let V := f ⁻¹ᵁ T
  let U := rationalRegularLocus C h⁻¹
  have hVU : V = U :=
    rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus
      C hC hnormal sC h hh
  let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 1
  let hU : IsAffineOpen U := hVU ▸ hV
  have eU : U ≤ f ⁻¹ᵁ T := by rw [← hVU]
  have hFinV : Finite {x : V // f x.1 =
      (projectiveInfinityPoint k : projectiveLine k)} := projectiveInfinityFiber_finite f
  have hFinU : Finite {x : U // f x.1 =
      (projectiveInfinityPoint k : projectiveLine k)} := by
    rw [← hVU]
    exact hFinV
  calc
    geometricInfinityFiberWeightedLength f sC =
        geometricFiberLocalLength f sC T V hV le_rfl
          (projectiveInfinityPoint k) (projectiveInfinityIdeal k) hFinV :=
      geometricInfinityFiberWeightedLength_eq_geometricFiberLocalLength f sC
    _ = geometricFiberLocalLength f sC T U hU eU
          (projectiveInfinityPoint k) (projectiveInfinityIdeal k) hFinU :=
      geometricFiberLocalLength_congr_open f sC T V U hV hU le_rfl eU
        (projectiveInfinityPoint k) (projectiveInfinityIdeal k) hFinV hFinU hVU
    _ = rationalInfinityFiberWeightedLocalLength C hC hnormal sC h hh hdom := by
      rfl

/-- For a nonglobal rational function on a proper normal curve, assuming
dominance of its glued map, the actual zero and pole order sums have the
same structural-residue-degree weight. -/
theorem rationalMap_weighted_zero_order_eq_pole_order
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh)
      (genericPoint C) = genericPoint (projectiveLine k)) :
    rationalZeroFiberWeightedOrder C hC hnormal sC h hh hdom =
      rationalInfinityFiberWeightedOrder C hC hnormal sC h hh hdom := by
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  letI : IsFinite f :=
    rationalFunctionProjectiveMap_isFinite_of_dominant C hC hnormal sC h hh hdom
  calc
    rationalZeroFiberWeightedOrder C hC hnormal sC h hh hdom =
        rationalZeroFiberWeightedLocalLength C hC hnormal sC h hh hdom :=
      (rationalZeroFiberWeightedLocalLength_eq_order C hC hnormal sC h hh hdom).symm
    _ = geometricZeroFiberWeightedLength f sC :=
      (rationalMap_geometricZero_eq_localLength C hC hnormal sC h hh hdom).symm
    _ = geometricInfinityFiberWeightedLength f sC :=
      rationalMap_geometric_zero_infinity_lengths_eq C hC hnormal sC h hh hdom
    _ = rationalInfinityFiberWeightedLocalLength C hC hnormal sC h hh hdom :=
      rationalMap_geometricInfinity_eq_localLength C hC hnormal sC h hh hdom
    _ = rationalInfinityFiberWeightedOrder C hC hnormal sC h hh hdom :=
      rationalInfinityFiberWeightedLocalLength_eq_order C hC hnormal sC h hh hdom

end Negativity
