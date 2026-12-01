import Negativity.LocalFiberLengthBridge

/-! The finite-map zero and infinity fiber local lengths in the actual
projective charts, displayed as principal quotients in source localizations. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

/-- The zero-fiber local quotient length is the length of the source
localization modulo the regular section representing `h`. -/
theorem rationalMap_zeroFiber_length_eq_localizedSection
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0)
    (q : Ideal Γ(C, rationalRegularLocus C h)) [q.IsPrime] :
    let U := rationalRegularLocus C h
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    let e : U ≤ f ⁻¹ᵁ T := by
      rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus]
    let R := Γ(projectiveLine k, T)
    let S := Γ(C, U)
    letI : Algebra R S := (f.appLE T U e).hom.toAlgebra
    Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸
        (projectiveZeroIdeal k).map (algebraMap R (Localization.AtPrime q))) =
      Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸
          Ideal.span {((algebraMap S (Localization.AtPrime q))
            (rationalRegularSection C h))}) := by
  let U := rationalRegularLocus C h
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  let e : U ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus]
  let R := Γ(projectiveLine k, T)
  let S := Γ(C, U)
  letI : Algebra R S := (f.appLE T U e).hom.toAlgebra
  rw [projectiveZeroIdeal_eq_span_coordinate]
  exact principalFiber_length_atPrime R S
    ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X)
    (rationalRegularSection C h)
    (rationalFunctionProjectiveMap_firstChart_coordinate C hC hnormal sC h hh)
    q

/-- The infinity-fiber local quotient length is the length of the source
localization modulo the regular section representing `h⁻¹`. -/
theorem rationalMap_infinityFiber_length_eq_localizedSection
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0)
    (q : Ideal Γ(C, rationalRegularLocus C h⁻¹)) [q.IsPrime] :
    let V := rationalRegularLocus C h⁻¹
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    let e : V ≤ f ⁻¹ᵁ T := by
      rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus]
    let R := Γ(projectiveLine k, T)
    let S := Γ(C, V)
    letI : Algebra R S := (f.appLE T V e).hom.toAlgebra
    Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸
        (projectiveInfinityIdeal k).map (algebraMap R (Localization.AtPrime q))) =
      Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸
          Ideal.span {((algebraMap S (Localization.AtPrime q))
            (rationalRegularSection C h⁻¹))}) := by
  let V := rationalRegularLocus C h⁻¹
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  let e : V ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus]
  let R := Γ(projectiveLine k, T)
  let S := Γ(C, V)
  letI : Algebra R S := (f.appLE T V e).hom.toAlgebra
  rw [projectiveInfinityIdeal_eq_span_coordinate]
  exact principalFiber_length_atPrime R S
    ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X)
    (rationalRegularSection C h⁻¹)
    (rationalFunctionProjectiveMap_secondChart_coordinate C hC hnormal sC h hh)
    q

/-- The explicit local-ring equivalence for a point in an affine open:
its stalk is the localization of that open's section ring at the point's
corresponding prime. -/
noncomputable def affineOpen_localizationEquivStalk
    (C : Scheme.{u}) (U : C.Opens) (hU : IsAffineOpen U) (x : U) :
    Localization.AtPrime (hU.primeIdealOf x).asIdeal ≃ₐ[Γ(C, U)]
      C.presheaf.stalk x := by
  letI := C.presheaf.algebra_section_stalk x
  letI := hU.isLocalization_stalk x
  exact (IsLocalization.algEquiv
    (hU.primeIdealOf x).asIdeal.primeCompl
    (C.presheaf.stalk x)
    (Localization.AtPrime (hU.primeIdealOf x).asIdeal)).symm

/-- A principal quotient in the affine chart's localization has exactly
the same length as the quotient of the corresponding geometric stalk by
the germ of that section. -/
theorem affineOpen_localizedPrincipal_length_eq_stalk
    (C : Scheme.{u}) (U : C.Opens) (hU : IsAffineOpen U)
    (x : U) (r : Γ(C, U)) :
    let q := (hU.primeIdealOf x).asIdeal
    Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸ Ideal.span
        {((algebraMap Γ(C, U) (Localization.AtPrime q)) r)}) =
      Module.length (C.presheaf.stalk x)
        (C.presheaf.stalk x ⧸ Ideal.span
          {C.presheaf.germ U x x.2 r}) := by
  let q := (hU.primeIdealOf x).asIdeal
  letI := C.presheaf.algebra_section_stalk x
  let E := affineOpen_localizationEquivStalk C U hU x
  have he : E (algebraMap Γ(C, U) (Localization.AtPrime q) r) =
      C.presheaf.germ U x x.2 r := by
    change E (algebraMap Γ(C, U) (Localization.AtPrime q) r) =
      algebraMap Γ(C, U) (C.presheaf.stalk x) r
    exact E.commutes r
  rw [← he]
  exact principalQuotient_length_eq_of_ringEquiv
    (Localization.AtPrime q) (C.presheaf.stalk x) E.toRingEquiv
    (algebraMap Γ(C, U) (Localization.AtPrime q) r)

/-- At a codimension-one point in an affine regular locus, the zero-fiber
local quotient length is the scheme-theoretic order of `h`. The affine
hypothesis is supplied by finiteness of the rational map in applications. -/
theorem rationalMap_zeroFiber_length_eq_order_atPoint
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0)
    (hU : IsAffineOpen (rationalRegularLocus C h))
    (x : rationalRegularLocus C h) (hx : coheight (x : C) = 1) :
    let U := rationalRegularLocus C h
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    let R := Γ(projectiveLine k, T)
    let S := Γ(C, U)
    letI : Algebra R S := (f.appLE T U
      (by rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus])).hom.toAlgebra
    let q := (hU.primeIdealOf x).asIdeal
    ∃ n : ℕ,
      Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸
          (projectiveZeroIdeal k).map (algebraMap R (Localization.AtPrime q))) = n ∧
      C.ord h x = n := by
  let U := rationalRegularLocus C h
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  let e : U ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus]
  let R := Γ(projectiveLine k, T)
  let S := Γ(C, U)
  letI : Algebra R S := (f.appLE T U e).hom.toAlgebra
  let q := (hU.primeIdealOf x).asIdeal
  let a := rationalRegularSection C h
  haveI : Nonempty U := ⟨⟨genericPoint C,
    genericPoint_mem_rationalRegularLocus C h⟩⟩
  have hval : C.germToFunctionField U a = h := rationalRegularSection_value C h
  have ha : a ≠ 0 := by
    intro hz
    apply hh
    rw [← hval, hz, map_zero]
  obtain ⟨n, hn, hnord⟩ :=
    scheme_ord_of_regular_eq_local_length C x x.2 hx a ha
  refine ⟨n, ?_, ?_⟩
  · calc
      Module.length (Localization.AtPrime q)
          (Localization.AtPrime q ⧸
            (projectiveZeroIdeal k).map (algebraMap R (Localization.AtPrime q))) =
        Module.length (Localization.AtPrime q)
          (Localization.AtPrime q ⧸ Ideal.span
            {((algebraMap S (Localization.AtPrime q)) a)}) :=
              rationalMap_zeroFiber_length_eq_localizedSection
                C hC hnormal sC h hh q
      _ = Module.length (C.presheaf.stalk x)
          (C.presheaf.stalk x ⧸ Ideal.span
            {C.presheaf.germ U x x.2 a}) :=
              affineOpen_localizedPrincipal_length_eq_stalk C U hU x a
      _ = n := hn
  · change C.ord (C.germToFunctionField U a) x = n at hnord
    rw [hval] at hnord
    exact hnord

/-- At a codimension-one point of the reciprocal affine chart, the
infinity-fiber local quotient length is the order of `h⁻¹`. -/
theorem rationalMap_infinityFiber_length_eq_order_atPoint
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0)
    (hV : IsAffineOpen (rationalRegularLocus C h⁻¹))
    (x : rationalRegularLocus C h⁻¹) (hx : coheight (x : C) = 1) :
    let V := rationalRegularLocus C h⁻¹
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    let R := Γ(projectiveLine k, T)
    let S := Γ(C, V)
    letI : Algebra R S := (f.appLE T V
      (by rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus])).hom.toAlgebra
    let q := (hV.primeIdealOf x).asIdeal
    ∃ n : ℕ,
      Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸
          (projectiveInfinityIdeal k).map (algebraMap R (Localization.AtPrime q))) = n ∧
      C.ord h⁻¹ x = n := by
  let V := rationalRegularLocus C h⁻¹
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  let e : V ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus]
  let R := Γ(projectiveLine k, T)
  let S := Γ(C, V)
  letI : Algebra R S := (f.appLE T V e).hom.toAlgebra
  let q := (hV.primeIdealOf x).asIdeal
  let a := rationalRegularSection C h⁻¹
  haveI : Nonempty V := ⟨⟨genericPoint C,
    genericPoint_mem_rationalRegularLocus C h⁻¹⟩⟩
  have hval : C.germToFunctionField V a = h⁻¹ := rationalRegularSection_value C h⁻¹
  have ha : a ≠ 0 := by
    intro hz
    have hhinv : h⁻¹ ≠ 0 := inv_ne_zero hh
    apply hhinv
    rw [← hval, hz, map_zero]
  obtain ⟨n, hn, hnord⟩ :=
    scheme_ord_of_regular_eq_local_length C x x.2 hx a ha
  refine ⟨n, ?_, ?_⟩
  · calc
      Module.length (Localization.AtPrime q)
          (Localization.AtPrime q ⧸
            (projectiveInfinityIdeal k).map (algebraMap R (Localization.AtPrime q))) =
        Module.length (Localization.AtPrime q)
          (Localization.AtPrime q ⧸ Ideal.span
            {((algebraMap S (Localization.AtPrime q)) a)}) :=
              rationalMap_infinityFiber_length_eq_localizedSection
                C hC hnormal sC h hh q
      _ = Module.length (C.presheaf.stalk x)
          (C.presheaf.stalk x ⧸ Ideal.span
            {C.presheaf.germ V x x.2 a}) :=
              affineOpen_localizedPrincipal_length_eq_stalk C V hV x a
      _ = n := hn
  · change C.ord (C.germToFunctionField V a) x = n at hnord
    rw [hval] at hnord
    exact hnord

end Negativity
