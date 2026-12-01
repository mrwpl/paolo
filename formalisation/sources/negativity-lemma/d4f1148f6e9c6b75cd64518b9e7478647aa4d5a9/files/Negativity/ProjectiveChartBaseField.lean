import Negativity.ProjectiveFiberPoints

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem firstProjectiveChart_baseRingHom
    (k : Type u) [Field k] :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    (firstProjectiveChartSectionRingEquiv k).toRingHom.comp
      (U.topIso.hom.hom.comp
        (baseRingHomOnOpen (projectiveLineStructureMap k) U)) =
      Polynomial.C := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  apply RingHom.ext
  intro r
  let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
    (X_mem_one (k := k) 0) (by decide)
  change (firstProjectiveCoordinateRingEquiv k)
    ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
      (standardGrading k) (MvPolynomial.X 0)))).hom
      (e.inv.appTop
        (U.topIso.symm.hom (U.topIso.hom
          (baseRingHomOnOpen (projectiveLineStructureMap k) U r))))) =
      Polynomial.C r
  simp only [Iso.symm_hom, Iso.hom_inv_id_apply]
  have hm : e.inv ≫ U.ι ≫ projectiveLineStructureMap k =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.fromZeroRingHom (standardGrading k)
          (.powers (MvPolynomial.X 0)))) ≫
        Spec.map (CommRingCat.ofHom (degreeZeroRingEquiv k).toRingHom) := by
    simp only [e, U, projectiveLineStructureMap,
      Proj.basicOpenIsoSpec_inv_ι_assoc,
      Proj.awayι_toSpecZero_assoc]
    rfl
  let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0)
  let B := (standardGrading k) 0
  let d : k →+* B := (degreeZeroRingEquiv k).toRingHom
  let z : B →+* A := HomogeneousLocalization.fromZeroRingHom
    (standardGrading k) (.powers (MvPolynomial.X 0))
  have hcat :
      (Scheme.ΓSpecIso (.of k)).inv ≫
        (U.ι ≫ projectiveLineStructureMap k).appTop ≫ e.inv.appTop ≫
        (Scheme.ΓSpecIso (.of A)).hom =
      CommRingCat.ofHom (z.comp d) := by
    calc
      _ = (Scheme.ΓSpecIso (.of k)).inv ≫
            (e.inv ≫ U.ι ≫ projectiveLineStructureMap k).appTop ≫
            (Scheme.ΓSpecIso (.of A)).hom := by
              simp only [Scheme.Hom.comp_appTop, Category.assoc]
      _ = (Scheme.ΓSpecIso (.of k)).inv ≫
            (Spec.map (CommRingCat.ofHom z) ≫
              Spec.map (CommRingCat.ofHom d)).appTop ≫
            (Scheme.ΓSpecIso (.of A)).hom := by rw [hm]
      _ = CommRingCat.ofHom (z.comp d) := by
            simp only [Scheme.Hom.comp_appTop, ← Category.assoc]
            rw [← Scheme.ΓSpecIso_inv_naturality]
            simp only [Category.assoc]
            rw [Scheme.ΓSpecIso_naturality]
            simp [z, d]
  unfold baseRingHomOnOpen
  change (firstProjectiveCoordinateRingEquiv k)
    (((Scheme.ΓSpecIso (.of k)).inv ≫
        (U.ι ≫ projectiveLineStructureMap k).appTop ≫ e.inv.appTop ≫
        (Scheme.ΓSpecIso (.of A)).hom) r) = Polynomial.C r
  rw [hcat]
  change firstProjectiveCoordinateEval k (z (d r)) = Polynomial.C r
  change firstProjectiveCoordinateEval k (firstProjectiveConstant k r) =
    Polynomial.C r
  exact firstProjectiveCoordinateEval_C k r

theorem secondProjectiveChart_baseRingHom
    (k : Type u) [Field k] :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    (secondProjectiveChartSectionRingEquiv k).toRingHom.comp
      (U.topIso.hom.hom.comp
        (baseRingHomOnOpen (projectiveLineStructureMap k) U)) =
      Polynomial.C := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  apply RingHom.ext
  intro r
  let e := Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
    (X_mem_one (k := k) 1) (by decide)
  change (secondProjectiveCoordinateRingEquiv k)
    ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
      (standardGrading k) (MvPolynomial.X 1)))).hom
      (e.inv.appTop
        (U.topIso.symm.hom (U.topIso.hom
          (baseRingHomOnOpen (projectiveLineStructureMap k) U r))))) =
      Polynomial.C r
  simp only [Iso.symm_hom, Iso.hom_inv_id_apply]
  have hm : e.inv ≫ U.ι ≫ projectiveLineStructureMap k =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.fromZeroRingHom (standardGrading k)
          (.powers (MvPolynomial.X 1)))) ≫
        Spec.map (CommRingCat.ofHom (degreeZeroRingEquiv k).toRingHom) := by
    simp only [e, U, projectiveLineStructureMap,
      Proj.basicOpenIsoSpec_inv_ι_assoc,
      Proj.awayι_toSpecZero_assoc]
    rfl
  let A := HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1)
  let B := (standardGrading k) 0
  let d : k →+* B := (degreeZeroRingEquiv k).toRingHom
  let z : B →+* A := HomogeneousLocalization.fromZeroRingHom
    (standardGrading k) (.powers (MvPolynomial.X 1))
  have hcat :
      (Scheme.ΓSpecIso (.of k)).inv ≫
        (U.ι ≫ projectiveLineStructureMap k).appTop ≫ e.inv.appTop ≫
        (Scheme.ΓSpecIso (.of A)).hom =
      CommRingCat.ofHom (z.comp d) := by
    calc
      _ = (Scheme.ΓSpecIso (.of k)).inv ≫
            (e.inv ≫ U.ι ≫ projectiveLineStructureMap k).appTop ≫
            (Scheme.ΓSpecIso (.of A)).hom := by
              simp only [Scheme.Hom.comp_appTop, Category.assoc]
      _ = (Scheme.ΓSpecIso (.of k)).inv ≫
            (Spec.map (CommRingCat.ofHom z) ≫
              Spec.map (CommRingCat.ofHom d)).appTop ≫
            (Scheme.ΓSpecIso (.of A)).hom := by rw [hm]
      _ = CommRingCat.ofHom (z.comp d) := by
            simp only [Scheme.Hom.comp_appTop, ← Category.assoc]
            rw [← Scheme.ΓSpecIso_inv_naturality]
            simp only [Category.assoc]
            rw [Scheme.ΓSpecIso_naturality]
            simp [z, d]
  unfold baseRingHomOnOpen
  change (secondProjectiveCoordinateRingEquiv k)
    (((Scheme.ΓSpecIso (.of k)).inv ≫
        (U.ι ≫ projectiveLineStructureMap k).appTop ≫ e.inv.appTop ≫
        (Scheme.ΓSpecIso (.of A)).hom) r) = Polynomial.C r
  rw [hcat]
  change secondProjectiveCoordinateEval k (z (d r)) = Polynomial.C r
  change secondProjectiveCoordinateEval k (secondProjectiveConstant k r) =
    Polynomial.C r
  exact secondProjectiveCoordinateEval_C k r


private theorem polynomialCoordinate_symm_comp_constants
    {k R : Type u} [Field k] [CommRing R]
    (e : R ≃+* Polynomial k) (b : k →+* R)
    (hb : e.toRingHom.comp b = Polynomial.C) :
    e.symm.toRingHom.comp Polynomial.C = b := by
  apply RingHom.ext
  intro r
  apply e.injective
  have h := congrArg (fun F : k →+* Polynomial k => F r) hb
  simpa using h.symm

theorem firstProjectiveChart_constant_eq_base
    (k : Type u) [Field k] :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    (firstProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C =
      U.topIso.hom.hom.comp
        (baseRingHomOnOpen (projectiveLineStructureMap k) U) := by
  exact polynomialCoordinate_symm_comp_constants
    (firstProjectiveChartSectionRingEquiv k) _
      (firstProjectiveChart_baseRingHom k)

theorem secondProjectiveChart_constant_eq_base
    (k : Type u) [Field k] :
    let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    (secondProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C =
      U.topIso.hom.hom.comp
        (baseRingHomOnOpen (projectiveLineStructureMap k) U) := by
  exact polynomialCoordinate_symm_comp_constants
    (secondProjectiveChartSectionRingEquiv k) _
      (secondProjectiveChart_baseRingHom k)

end Negativity
