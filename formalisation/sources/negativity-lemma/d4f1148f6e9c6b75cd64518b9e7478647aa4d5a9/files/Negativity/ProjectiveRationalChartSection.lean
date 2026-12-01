import Negativity.ProjectiveRationalFiberLoci

/-! The coordinate section of the glued rational map on its exact affine
chart preimage. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem openImmersion_appLE_self_top {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
  simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
  congr 1

private theorem appLE_apply_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (hfg : f = g) (T : Y.Opens) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ T)
    (e' : (⊤ : X.Opens) ≤ g ⁻¹ᵁ T) (r : Γ(Y, T)) :
    f.appLE T ⊤ e r = g.appLE T ⊤ e' r := by
  cases hfg
  rfl

/-- On the exact first affine preimage of the glued rational map, the
actual chart coordinate pulls back to the canonical regular section of `h`. -/
theorem rationalFunctionProjectiveMap_firstChart_coordinate
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    let U := rationalRegularLocus C h
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    let e : U ≤ f ⁻¹ᵁ T := by
      rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus]
    f.appLE T U e ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X) =
      rationalRegularSection C h := by
  let U := rationalRegularLocus C h
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  let e : U ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus]
  have e' : (⊤ : U.toScheme.Opens) ≤ (U.ι ≫ f) ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_restrict_first C hC hnormal sC h hh]
    rw [firstOverlapAffineMap_preimage_firstChart]
  have hcomp := Scheme.Hom.appLE_comp_appLE U.ι f T U ⊤ e
    U.ι_preimage_self.ge
  rw [openImmersion_appLE_self_top] at hcomp
  have hdirect : (U.ι ≫ f).appLE T ⊤ e'
      ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X) =
        U.topIso.inv (rationalRegularSection C h) := by
    let g := firstOverlapAffineMap U.toScheme (baseRingHomOnOpen sC U)
      (U.topIso.inv (rationalRegularSection C h))
    have hfg : U.ι ≫ f = g :=
      rationalFunctionProjectiveMap_restrict_first C hC hnormal sC h hh
    have eg : (⊤ : U.toScheme.Opens) ≤ g ⁻¹ᵁ T := by
      rw [firstOverlapAffineMap_preimage_firstChart]
    exact (appLE_apply_congr hfg T e' eg _).trans
      (firstOverlapAffineMap_appLE_coordinate U.toScheme
        (baseRingHomOnOpen sC U)
        (U.topIso.inv (rationalRegularSection C h)))
  have heval := congrArg (fun q : Γ(projectiveLine k, T) ⟶ Γ(U.toScheme, ⊤) =>
      q ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X)) hcomp
  rw [CommRingCat.comp_apply] at heval
  have hval : U.topIso.inv
      (f.appLE T U e ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X)) =
        U.topIso.inv (rationalRegularSection C h) := by
    exact heval.trans (by convert hdirect using 1)
  have hcancel (z : Γ(C, U)) : U.topIso.hom (U.topIso.inv z) = z := by
    have hz := congrArg (fun q : Γ(C, U) ⟶ Γ(C, U) => q z)
      U.topIso.inv_hom_id
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hz
  have hz := congrArg U.topIso.hom hval
  simpa only [hcancel] using hz

/-- On the exact reciprocal affine preimage of the glued rational map,
the actual chart coordinate pulls back to the canonical section of `h⁻¹`. -/
theorem rationalFunctionProjectiveMap_secondChart_coordinate
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    let V := rationalRegularLocus C h⁻¹
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    let e : V ≤ f ⁻¹ᵁ T := by
      rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus]
    f.appLE T V e ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X) =
      rationalRegularSection C h⁻¹ := by
  let V := rationalRegularLocus C h⁻¹
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
  let e : V ≤ f ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus]
  have e' : (⊤ : V.toScheme.Opens) ≤ (V.ι ≫ f) ⁻¹ᵁ T := by
    rw [rationalFunctionProjectiveMap_restrict_second C hC hnormal sC h hh]
    rw [secondAffineChartMap_preimage_secondChart]
  have hcomp := Scheme.Hom.appLE_comp_appLE V.ι f T V ⊤ e
    V.ι_preimage_self.ge
  rw [openImmersion_appLE_self_top] at hcomp
  have hdirect : (V.ι ≫ f).appLE T ⊤ e'
      ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X) =
        V.topIso.inv (rationalRegularSection C h⁻¹) := by
    let g := secondAffineChartMap V.toScheme (baseRingHomOnOpen sC V)
      (V.topIso.inv (rationalRegularSection C h⁻¹))
    have hfg : V.ι ≫ f = g :=
      rationalFunctionProjectiveMap_restrict_second C hC hnormal sC h hh
    have eg : (⊤ : V.toScheme.Opens) ≤ g ⁻¹ᵁ T := by
      rw [secondAffineChartMap_preimage_secondChart]
    exact (appLE_apply_congr hfg T e' eg _).trans
      (secondAffineChartMap_appLE_coordinate V.toScheme
        (baseRingHomOnOpen sC V)
        (V.topIso.inv (rationalRegularSection C h⁻¹)))
  have heval := congrArg (fun q : Γ(projectiveLine k, T) ⟶ Γ(V.toScheme, ⊤) =>
      q ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X)) hcomp
  rw [CommRingCat.comp_apply] at heval
  have hval : V.topIso.inv
      (f.appLE T V e ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X)) =
        V.topIso.inv (rationalRegularSection C h⁻¹) := by
    exact heval.trans (by convert hdirect using 1)
  have hcancel (z : Γ(C, V)) : V.topIso.hom (V.topIso.inv z) = z := by
    have hz := congrArg (fun q : Γ(C, V) ⟶ Γ(C, V) => q z)
      V.topIso.inv_hom_id
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hz
  have hz := congrArg V.topIso.hom hval
  simpa only [hcancel] using hz

/-- On the actual first affine preimage of the glued map, the zero-fiber
ideal extends to the principal ideal generated by the regular `h` section. -/
theorem rationalFunctionProjectiveMap_zeroFiberIdeal
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    let U := rationalRegularLocus C h
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    let e : U ≤ f ⁻¹ᵁ T := by
      rw [rationalFunctionProjectiveMap_firstChart_preimage_eq_regularLocus]
    Ideal.map (f.appLE T U e).hom (projectiveZeroIdeal k) =
      Ideal.span {rationalRegularSection C h} := by
  dsimp only
  rw [projectiveZeroIdeal_eq_span_coordinate, Ideal.map_span]
  simp only [Set.image_singleton]
  rw [rationalFunctionProjectiveMap_firstChart_coordinate]

/-- On the actual second affine preimage, the infinity-fiber ideal extends
to the principal ideal generated by the regular `h⁻¹` section. -/
theorem rationalFunctionProjectiveMap_infinityFiberIdeal
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    let V := rationalRegularLocus C h⁻¹
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let f := rationalFunctionProjectiveMap C hC hnormal sC h hh
    let e : V ≤ f ⁻¹ᵁ T := by
      rw [rationalFunctionProjectiveMap_secondChart_preimage_eq_inverseRegularLocus]
    Ideal.map (f.appLE T V e).hom (projectiveInfinityIdeal k) =
      Ideal.span {rationalRegularSection C h⁻¹} := by
  dsimp only
  rw [projectiveInfinityIdeal_eq_span_coordinate, Ideal.map_span]
  simp only [Set.image_singleton]
  rw [rationalFunctionProjectiveMap_secondChart_coordinate]

end Negativity
