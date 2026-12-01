import Negativity.ProjectiveLineDimension

/-! Base-field compatibility of the direct glued projective map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

theorem firstAffineChart_over_base {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    firstOverlapAffineMap X φ a ≫ projectiveLineStructureMap k =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
  unfold firstOverlapAffineMap projectiveLineStructureMap
  simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc,
    Proj.awayι_toSpecZero_assoc]
  change X.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp))) ≫
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
      (standardGrading k) (.powers (MvPolynomial.X 0)))) ≫
    Spec.map (CommRingCat.ofHom (degreeZeroRingEquiv k).toRingHom) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)
  simp only [← Spec.map_comp_assoc]
  rw [← Spec.map_comp]
  have hcat :
      CommRingCat.ofHom (degreeZeroRingEquiv k).toRingHom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
          (standardGrading k) (.powers (MvPolynomial.X 0))) ≫
          CommRingCat.ofHom
            (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)) =
        CommRingCat.ofHom φ := by
    ext r
    change (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp))
      (HomogeneousLocalization.fromZeroRingHom (standardGrading k)
        (.powers (MvPolynomial.X 0)) ((degreeZeroRingEquiv k) r)) = φ r
    have heq := congrArg
      (fun g : ((standardGrading k) 0) →+* Γ(X, ⊤) =>
        g ((degreeZeroRingEquiv k) r))
      (awayCoordinateEval_fromZero X φ a)
    simpa using heq
  rw [hcat]

theorem secondAffineChart_over_base {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    secondAffineChartMap X φ b ≫ projectiveLineStructureMap k =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
  unfold secondAffineChartMap projectiveLineStructureMap
  simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc,
    Proj.awayι_toSpecZero_assoc]
  change X.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom
      (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp))) ≫
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
      (standardGrading k) (.powers (MvPolynomial.X 1)))) ≫
    Spec.map (CommRingCat.ofHom (degreeZeroRingEquiv k).toRingHom) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)
  simp only [← Spec.map_comp_assoc]
  rw [← Spec.map_comp]
  have hcat :
      CommRingCat.ofHom (degreeZeroRingEquiv k).toRingHom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
          (standardGrading k) (.powers (MvPolynomial.X 1))) ≫
          CommRingCat.ofHom
            (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)) =
        CommRingCat.ofHom φ := by
    ext r
    change (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp))
      (HomogeneousLocalization.fromZeroRingHom (standardGrading k)
        (.powers (MvPolynomial.X 1)) ((degreeZeroRingEquiv k) r)) = φ r
    have heq := congrArg
      (fun g : ((standardGrading k) 0) →+* Γ(X, ⊤) =>
        g ((degreeZeroRingEquiv k) r))
      (awayCoordinateEvalAt_second_fromZero X φ b)
    simpa using heq
  rw [hcat]

theorem toSpecΓ_baseRingHomOnOpen {k : Type u} [Field k]
    {C : Scheme.{u}} (sC : C ⟶ Spec (.of k)) (U : C.Opens) :
    U.toScheme.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (baseRingHomOnOpen sC U)) = U.ι ≫ sC := by
  unfold baseRingHomOnOpen
  change U.toScheme.toSpecΓ ≫
    Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ (U.ι ≫ sC).appTop) = U.ι ≫ sC
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem glueTwoOpenMaps_over_base {C Y Z : Scheme.{u}}
    (U V : C.Opens) (hcover : U ⊔ V = ⊤)
    (fU : U.toScheme ⟶ Y) (fV : V.toScheme ⟶ Y)
    (hUV : Limits.pullback.fst U.ι V.ι ≫ fU = Limits.pullback.snd U.ι V.ι ≫ fV)
    (hVU : Limits.pullback.fst V.ι U.ι ≫ fV = Limits.pullback.snd V.ι U.ι ≫ fU)
    (g : Y ⟶ Z) (s : C ⟶ Z)
    (hU : fU ≫ g = U.ι ≫ s) (hV : fV ≫ g = V.ι ≫ s) :
    glueTwoOpenMaps U V hcover fU fV hUV hVU ≫ g = s := by
  let Ω : Bool → C.Opens := fun i => if i then U else V
  have hΩ : TopologicalSpace.IsOpenCover Ω := by
    simpa [TopologicalSpace.IsOpenCover, Ω, iSup_bool_eq] using hcover
  let 𝒰 := C.openCoverOfIsOpenCover Ω hΩ
  refine Scheme.Cover.hom_ext 𝒰 _ _ (fun i => ?_)
  cases i
  · change V.ι ≫ (glueTwoOpenMaps U V hcover fU fV hUV hVU ≫ g) = V.ι ≫ s
    rw [← Category.assoc, glueTwoOpenMaps_restrict_right, hV]
  · change U.ι ≫ (glueTwoOpenMaps U V hcover fU fV hUV hVU ≫ g) = U.ι ≫ s
    rw [← Category.assoc, glueTwoOpenMaps_restrict_left, hU]

/-- The glued rational map is a morphism over the original base field. -/
theorem rationalFunctionProjectiveMap_over_base {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) (h : C.functionField) (hh : h ≠ 0) :
    rationalFunctionProjectiveMap C hC hnormal sC h hh ≫
      projectiveLineStructureMap k = sC := by
  let U := rationalRegularLocus C h
  let V := rationalRegularLocus C h⁻¹
  let fU := firstOverlapAffineMap U.toScheme
    (baseRingHomOnOpen sC U) (U.topIso.inv (rationalRegularSection C h))
  let fV := secondAffineChartMap V.toScheme
    (baseRingHomOnOpen sC V) (V.topIso.inv (rationalRegularSection C h⁻¹))
  have hUV : Limits.pullback.fst U.ι V.ι ≫ fU =
      Limits.pullback.snd U.ι V.ι ≫ fV :=
    rationalAffineCharts_compatible C sC h hh
  change glueTwoOpenMaps U V
    (rationalRegularLocus_sup_inv_eq_top C hC hnormal h)
    fU fV hUV (compatible_on_pullback_swap U V fU fV hUV) ≫
      projectiveLineStructureMap k = sC
  apply glueTwoOpenMaps_over_base U V _ fU fV _ _ _ sC
  · change firstOverlapAffineMap U.toScheme
      (baseRingHomOnOpen sC U) (U.topIso.inv (rationalRegularSection C h)) ≫
        projectiveLineStructureMap k = U.ι ≫ sC
    rw [firstAffineChart_over_base]
    exact toSpecΓ_baseRingHomOnOpen sC U
  · change secondAffineChartMap V.toScheme
      (baseRingHomOnOpen sC V) (V.topIso.inv (rationalRegularSection C h⁻¹)) ≫
        projectiveLineStructureMap k = V.ι ≫ sC
    rw [secondAffineChart_over_base]
    exact toSpecΓ_baseRingHomOnOpen sC V

/-- The rational projective map from a proper normal curve is proper. -/
theorem rationalFunctionProjectiveMap_isProper {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0) :
    IsProper (rationalFunctionProjectiveMap C hC hnormal sC h hh) :=
  isProper_of_map_over_projectiveLine sC _
    (rationalFunctionProjectiveMap_over_base C hC hnormal sC h hh)

private local instance projectiveLine_integral_instance
    (k : Type u) [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

/-- The established finite-curve criterion now applies to the actual glued
projective map once dominance of the rational function is supplied. -/
theorem rationalFunctionProjectiveMap_isFinite_of_dominant
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (h : C.functionField) (hh : h ≠ 0)
    (hdom : (rationalFunctionProjectiveMap C hC hnormal sC h hh).base
      (genericPoint C) = genericPoint (projectiveLine k)) :
    IsFinite (rationalFunctionProjectiveMap C hC hnormal sC h hh) := by
  letI : IsProper (rationalFunctionProjectiveMap C hC hnormal sC h hh) :=
    rationalFunctionProjectiveMap_isProper C hC hnormal sC h hh
  exact isFinite_of_dominant_proper_curves hC (projectiveLine_krullDim k) _ hdom

end Negativity
