import Negativity.ProjectiveChartBaseField

/-! Compatibility of scalar sections with restriction of a morphism to
affine opens. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

theorem baseRingHomOnOpen_resLE
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (sY : Y ⟶ Spec (.of k))
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V e).appTop.hom.comp (baseRingHomOnOpen sY U) =
      baseRingHomOnOpen (f ≫ sY) V := by
  let g := f.resLE U V e
  have hm : g ≫ U.ι ≫ sY = V.ι ≫ (f ≫ sY) := by
    dsimp only [g]
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  change (((Scheme.ΓSpecIso (.of k)).inv ≫
    (U.ι ≫ sY).appTop ≫ g.appTop).hom) =
    (((Scheme.ΓSpecIso (.of k)).inv ≫
      (V.ι ≫ (f ≫ sY)).appTop).hom)
  rw [← Scheme.Hom.comp_appTop]
  rw [hm]

/-- After transport from the restricted schemes to section rings on
their opens, the base-field map commutes with the affine chart map. -/
theorem baseRingHomOnOpen_appLE
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (sY : Y ⟶ Spec (.of k))
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V e).hom.comp
      (U.topIso.hom.hom.comp (baseRingHomOnOpen sY U)) =
      V.topIso.hom.hom.comp (baseRingHomOnOpen (f ≫ sY) V) := by
  apply RingHom.ext
  intro r
  let g := f.resLE U V e
  have hb := congrArg (fun φ : k →+* Γ(V.toScheme, ⊤) => φ r)
    (baseRingHomOnOpen_resLE f sY U V e)
  change g.appTop (baseRingHomOnOpen sY U r) =
    baseRingHomOnOpen (f ≫ sY) V r at hb
  have hc := congrArg V.topIso.hom hb
  change V.topIso.hom (g.appTop (baseRingHomOnOpen sY U r)) =
    V.topIso.hom (baseRingHomOnOpen (f ≫ sY) V r) at hc
  simp only [g, Scheme.Hom.resLE_app_top, CommRingCat.comp_apply] at hc
  simpa only [CategoryTheory.Iso.inv_hom_id_apply, RingHom.comp_apply] using hc

/-- The scalar map on any source open lying above the first projective
chart is the pullback of the genuine structure map of `P¹ₖ`. -/
theorem firstProjectiveChart_constant_appLE_eq_base
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) (V : C.Opens)
    (e : V ≤ f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    (f.appLE T V e).hom.comp
      ((firstProjectiveChartSectionRingEquiv k).symm.toRingHom.comp
        Polynomial.C) =
      V.topIso.hom.hom.comp
        (baseRingHomOnOpen (f ≫ projectiveLineStructureMap k) V) := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  rw [firstProjectiveChart_constant_eq_base]
  exact baseRingHomOnOpen_appLE f (projectiveLineStructureMap k) T V e

theorem secondProjectiveChart_constant_appLE_eq_base
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) (V : C.Opens)
    (e : V ≤ f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    (f.appLE T V e).hom.comp
      ((secondProjectiveChartSectionRingEquiv k).symm.toRingHom.comp
        Polynomial.C) =
      V.topIso.hom.hom.comp
        (baseRingHomOnOpen (f ≫ projectiveLineStructureMap k) V) := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  rw [secondProjectiveChart_constant_eq_base]
  exact baseRingHomOnOpen_appLE f (projectiveLineStructureMap k) T V e

end Negativity
