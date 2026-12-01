import Negativity.ProjectiveChartFiberPullback

/-! Coordinate-pullback calculation for the direct affine chart map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem Xzero_mem_one {k : Type u} [Field k] :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- The canonical affine-chart section representing `T=X₁/X₀` is
transported to the explicit homogeneous-localization coordinate. -/
theorem firstProjectiveChartSectionCoordinate (k : Type u) [Field k] :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0)
    let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
      Xzero_mem_one (by decide)
    (Scheme.ΓSpecIso (.of A)).hom
      (e.inv.appTop
        (U.topIso.inv ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X))) =
      firstProjectiveCoordinate k := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0)
  let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
    Xzero_mem_one (by decide)
  haveI : IsIso e.inv := Iso.isIso_inv e
  haveI : IsIso e.inv.appTop := inferInstanceAs (IsIso (e.inv.app ⊤))
  let E : Γ(projectiveLine k, U) ≃+* A :=
    (U.topIso.symm ≪≫ asIso e.inv.appTop ≪≫ (Scheme.ΓSpecIso (.of A)))
      |>.commRingCatIsoToRingEquiv
  unfold firstProjectiveChartSectionRingEquiv
  change E (E.symm ((firstProjectiveCoordinateRingEquiv k).symm Polynomial.X)) =
    firstProjectiveCoordinate k
  rw [E.apply_symm_apply]
  apply (firstProjectiveCoordinateRingEquiv k).injective
  rw [RingEquiv.apply_symm_apply]
  change Polynomial.X = (firstProjectiveCoordinateEval k)
    (firstProjectiveCoordinate k)
  exact (firstProjectiveCoordinateEval_X k).symm

/-- The direct chart morphism pulls back the canonical projective coordinate
to the section used to define it. -/
theorem firstAffineChartMap_pullback_coordinate
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0)
    let ev : A →+* Γ(X, ⊤) :=
      awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)
    let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
      Xzero_mem_one (by decide)
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫ e.inv).appTop
      (U.topIso.inv ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X)) = a := by
  let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0)
  let ev : A →+* Γ(X, ⊤) :=
    awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)
  have hspec : (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev)).appTop =
      (Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom ev := by
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
    exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ev)
  dsimp only
  rw [← Category.assoc]
  rw [Scheme.Hom.comp_appTop, hspec]
  simp only [CommRingCat.comp_apply]
  rw [firstProjectiveChartSectionCoordinate]
  exact firstProjectiveCoordinateEval_section X φ a

private theorem Xone_mem_one {k : Type u} [Field k] :
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- The reciprocal affine coordinate `S=X₀/X₁` is the transported
homogeneous-localization coordinate. -/
theorem secondProjectiveChartSectionCoordinate (k : Type u) [Field k] :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1)
    let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
      Xone_mem_one (by decide)
    (Scheme.ΓSpecIso (.of A)).hom
      (e.inv.appTop
        (U.topIso.inv ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X))) =
      secondProjectiveCoordinate k := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1)
  let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
    Xone_mem_one (by decide)
  haveI : IsIso e.inv := Iso.isIso_inv e
  haveI : IsIso e.inv.appTop := inferInstanceAs (IsIso (e.inv.app ⊤))
  let E : Γ(projectiveLine k, U) ≃+* A :=
    (U.topIso.symm ≪≫ asIso e.inv.appTop ≪≫ (Scheme.ΓSpecIso (.of A)))
      |>.commRingCatIsoToRingEquiv
  unfold secondProjectiveChartSectionRingEquiv
  change E (E.symm ((secondProjectiveCoordinateRingEquiv k).symm Polynomial.X)) =
    secondProjectiveCoordinate k
  rw [E.apply_symm_apply]
  apply (secondProjectiveCoordinateRingEquiv k).injective
  rw [RingEquiv.apply_symm_apply]
  change Polynomial.X = (secondProjectiveCoordinateEval k)
    (secondProjectiveCoordinate k)
  exact (secondProjectiveCoordinateEval_X k).symm

/-- The reciprocal chart map pulls back its affine coordinate to `b`. -/
theorem secondAffineChartMap_pullback_coordinate
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1)
    let ev : A →+* Γ(X, ⊤) :=
      awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)
    let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
      Xone_mem_one (by decide)
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫ e.inv).appTop
      (U.topIso.inv ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X)) = b := by
  let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1)
  let ev : A →+* Γ(X, ⊤) :=
    awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)
  have hspec : (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev)).appTop =
      (Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom ev := by
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
    exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ev)
  dsimp only
  rw [← Category.assoc]
  rw [Scheme.Hom.comp_appTop, hspec]
  simp only [CommRingCat.comp_apply]
  rw [secondProjectiveChartSectionCoordinate]
  change (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp))
    (secondProjectiveCoordinate k) = b
  unfold secondProjectiveCoordinate
  rw [awayCoordinateEvalAt_mk]
  simp [reverseChartCoordinateMap]

/-- The nonzero locus of the first projective coordinate pulls back to the
nonzero locus of the defining regular section. -/
theorem firstAffineChartMap_preimage_coordinate_basicOpen
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0)
    let ev : A →+* Γ(X, ⊤) :=
      awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)
    let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
      Xzero_mem_one (by decide)
    let g : X ⟶ U.toScheme := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫ e.inv
    g ⁻¹ᵁ U.toScheme.basicOpen
      (U.topIso.inv ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X)) =
        X.basicOpen a := by
  dsimp only
  rw [Scheme.preimage_basicOpen]
  exact congrArg X.basicOpen (firstAffineChartMap_pullback_coordinate X φ a)

/-- The reciprocal nonzero locus pulls back to the nonzero locus of the
defining reciprocal section. -/
theorem secondAffineChartMap_preimage_coordinate_basicOpen
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1)
    let ev : A →+* Γ(X, ⊤) :=
      awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)
    let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
      Xone_mem_one (by decide)
    let g : X ⟶ U.toScheme := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫ e.inv
    g ⁻¹ᵁ U.toScheme.basicOpen
      (U.topIso.inv ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X)) =
        X.basicOpen b := by
  dsimp only
  rw [Scheme.preimage_basicOpen]
  exact congrArg X.basicOpen (secondAffineChartMap_pullback_coordinate X φ b)

/-- The zero fiber of the direct first affine chart map is cut out by the
actual regular section `a` in the source section ring. -/
theorem firstAffineChartMap_zeroFiberIdeal
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0)
    let ev : A →+* Γ(X, ⊤) :=
      awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)
    let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
      Xzero_mem_one (by decide)
    let g : X ⟶ U.toScheme := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫ e.inv
    Ideal.map g.appTop.hom (Ideal.map U.topIso.inv.hom (projectiveZeroIdeal k)) =
      Ideal.span {a} := by
  dsimp only
  rw [projectiveZeroIdeal_eq_span_coordinate, Ideal.map_span,
    Ideal.map_span]
  simp only [Set.image_singleton]
  rw [firstAffineChartMap_pullback_coordinate]

/-- The infinity fiber of the reciprocal affine chart map is cut out by
the actual reciprocal section `b`. -/
theorem secondAffineChartMap_infinityFiberIdeal
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1)
    let ev : A →+* Γ(X, ⊤) :=
      awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)
    let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
      Xone_mem_one (by decide)
    let g : X ⟶ U.toScheme := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫ e.inv
    Ideal.map g.appTop.hom (Ideal.map U.topIso.inv.hom (projectiveInfinityIdeal k)) =
      Ideal.span {b} := by
  dsimp only
  rw [projectiveInfinityIdeal_eq_span_coordinate, Ideal.map_span,
    Ideal.map_span]
  simp only [Set.image_singleton]
  rw [secondAffineChartMap_pullback_coordinate]

/-- The canonical open restriction of the direct first chart map is exactly
its explicit affine-chart factor. -/
theorem firstOverlapAffineMap_chartRestriction
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let f := firstOverlapAffineMap X φ a
    let e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U := by
      rw [firstOverlapAffineMap_preimage_firstChart]
    X.topIso.inv ≫ f.resLE U ⊤ e =
      X.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp))) ≫
        (Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
          Xzero_mem_one (by decide)).inv := by
  dsimp only
  apply (cancel_mono (Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)).ι).mp
  rw [Category.assoc, Scheme.Hom.resLE_comp_ι]
  rw [← Category.assoc, Scheme.toIso_inv_ι]
  simp [firstOverlapAffineMap, Category.assoc]

/-- The reciprocal map's canonical chart restriction is its explicit
affine-chart factor. -/
theorem secondAffineChartMap_chartRestriction
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let f := secondAffineChartMap X φ b
    let e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U := by
      rw [secondAffineChartMap_preimage_secondChart]
    X.topIso.inv ≫ f.resLE U ⊤ e =
      X.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp))) ≫
        (Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
          Xone_mem_one (by decide)).inv := by
  dsimp only
  apply (cancel_mono (Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)).ι).mp
  rw [Category.assoc, Scheme.Hom.resLE_comp_ι]
  rw [← Category.assoc, Scheme.toIso_inv_ι]
  simp [secondAffineChartMap, Category.assoc]

private theorem schemeTopIso_inv_appTop (X : Scheme.{u}) :
    X.topIso.inv.appTop = (⊤ : X.Opens).topIso.hom := by
  have h : X.topIso.hom.appTop = (⊤ : X.Opens).topIso.inv := by
    rfl
  have hcomp : (⊤ : X.Opens).topIso.inv ≫ X.topIso.inv.appTop = 𝟙 _ := by
    rw [← h, ← Scheme.Hom.comp_appTop, X.topIso.inv_hom_id]
    exact Scheme.Hom.id_appTop
  simpa only [IsIso.Iso.inv_inv] using (IsIso.eq_inv_of_hom_inv_id hcomp)

/-- Global sections of the canonical chart restriction, transported back
from the source top-open scheme, are the original `appLE` map. -/
theorem chartRestriction_appTop_eq_appLE
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) :
    (X.topIso.inv ≫ f.resLE U ⊤ e).appTop =
      U.topIso.hom ≫ f.appLE U ⊤ e := by
  rw [Scheme.Hom.comp_appTop, schemeTopIso_inv_appTop]
  change ((f.resLE U ⊤ e).app ⊤) ≫ (⊤ : X.Opens).topIso.hom = _
  rw [Scheme.Hom.resLE_app_top]
  calc
    (U.topIso.hom ≫ f.appLE U ⊤ e ≫ (⊤ : X.Opens).topIso.inv) ≫
        (⊤ : X.Opens).topIso.hom =
      (U.topIso.hom ≫ f.appLE U ⊤ e) ≫
        ((⊤ : X.Opens).topIso.inv ≫ (⊤ : X.Opens).topIso.hom) := by
          simp only [Category.assoc]
    _ = U.topIso.hom ≫ f.appLE U ⊤ e := by
      rw [Iso.inv_hom_id, Category.comp_id]

/-- The actual `appLE` section-ring map on the first Proj chart evaluates
the canonical coordinate at the regular section defining the direct map. -/
theorem firstOverlapAffineMap_appLE_coordinate
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let f := firstOverlapAffineMap X φ a
    let e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U := by
      rw [firstOverlapAffineMap_preimage_firstChart]
    f.appLE U ⊤ e ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X) = a := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let f := firstOverlapAffineMap X φ a
  let e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U := by
    rw [firstOverlapAffineMap_preimage_firstChart]
  have h := congrArg (fun g : X ⟶ U.toScheme => g.appTop)
    (firstOverlapAffineMap_chartRestriction X φ a)
  rw [chartRestriction_appTop_eq_appLE] at h
  have hcoord : U.topIso.hom
      (U.topIso.inv ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X)) =
      (firstProjectiveChartSectionRingEquiv k).symm Polynomial.X := by
    have he := congrArg (fun q : Γ(projectiveLine k, U) ⟶ Γ(projectiveLine k, U) =>
      q ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X))
      U.topIso.inv_hom_id
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using he
  have heval := congrArg (fun q : Γ(U.toScheme, ⊤) ⟶ Γ(X, ⊤) =>
      q (U.topIso.inv ((firstProjectiveChartSectionRingEquiv k).symm Polynomial.X))) h
  rw [CommRingCat.comp_apply, hcoord] at heval
  exact heval.trans (firstAffineChartMap_pullback_coordinate X φ a)

/-- The actual `appLE` map on the reciprocal Proj chart evaluates its
canonical coordinate at the section `b`. -/
theorem secondAffineChartMap_appLE_coordinate
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let f := secondAffineChartMap X φ b
    let e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U := by
      rw [secondAffineChartMap_preimage_secondChart]
    f.appLE U ⊤ e ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X) = b := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let f := secondAffineChartMap X φ b
  let e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U := by
    rw [secondAffineChartMap_preimage_secondChart]
  have h := congrArg (fun g : X ⟶ U.toScheme => g.appTop)
    (secondAffineChartMap_chartRestriction X φ b)
  rw [chartRestriction_appTop_eq_appLE] at h
  have hcoord : U.topIso.hom
      (U.topIso.inv ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X)) =
      (secondProjectiveChartSectionRingEquiv k).symm Polynomial.X := by
    have he := congrArg (fun q : Γ(projectiveLine k, U) ⟶ Γ(projectiveLine k, U) =>
      q ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X))
      U.topIso.inv_hom_id
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using he
  have heval := congrArg (fun q : Γ(U.toScheme, ⊤) ⟶ Γ(X, ⊤) =>
      q (U.topIso.inv ((secondProjectiveChartSectionRingEquiv k).symm Polynomial.X))) h
  rw [CommRingCat.comp_apply, hcoord] at heval
  exact heval.trans (secondAffineChartMap_pullback_coordinate X φ b)


end Negativity
