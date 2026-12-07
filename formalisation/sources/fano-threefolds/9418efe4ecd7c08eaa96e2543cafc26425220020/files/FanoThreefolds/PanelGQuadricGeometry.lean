import FanoThreefolds.PanelGQuadricTarget
import FanoThreefolds.CubicGeometry
import FanoThreefolds.CubicTransport

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace FanoThreefolds.PanelG

variable (k : Type u) [Field k] (F : polyGrading k 4 2)

/-- The coefficient morphism of the zero scheme of the quadric equation. -/
noncomputable abbrev quadricStructure :=
  (quadricThreefoldIdeal k F).subschemeι ≫ projToSpecCoeff k 4

theorem quadricEquation_cartier (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (quadricThreefoldIdeal k F) := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4)
    (2 : ℤ)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero
    (X := AlgebraicGeometry.Proj (polyGrading k 4))
    (twistingSheaf (polyGrading k 4) (2 : ℤ)) (degreeSection (polyGrading k 4) 2 F)
    (degreeSection_ne_zero k 4 2 F hF)

/-- Restriction from projective space identifies the global functions on the quadric
with the original coefficient field, giving connectedness. -/
theorem quadricEquation_connected (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) :
    ConnectedSpace (quadricThreefoldIdeal k F).subscheme := by
  let J := quadricThreefoldIdeal k F
  let s := quadricStructure k F
  obtain ⟨e⟩ := nonempty_structureSheafCohomologyIsoTwistCohomologyZero k 4 0 2
    J.subschemeι F hF (Scheme.IdealSheafData.ker_subschemeι J)
    (isZero_twistCohomology k 4 _ 0 (by omega))
    (isZero_twistCohomology k 4 _ 1 (by omega))
  have hzero : Module.finrank k
      (cohomologyOverField k s (SheafOfModules.unit J.subscheme.ringCatSheaf) 0) = 1 :=
    ((structureSheafCohomologyIsoCohomologyOverField k s 0).symm ≪≫ e ≪≫
      twistCohomologyZeroIsoCoeff k 4).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  letI : Algebra k Γ(J.subscheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  have hglobal : Module.finrank k Γ(J.subscheme, ⊤) = 1 :=
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans hzero
  letI := isIso_globalSections_of_finrank_eq_one s hglobal
  exact connectedSpace_of_isIso_globalSections k s

/-- A nonzero smooth quadric is a projective integral threefold. Its Cartier equation
lowers the relative dimension of polynomial projective four-space by one. -/
theorem quadricEquation_geometry (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (hs : Smooth (quadricStructure k F)) :
    IsProjectiveVariety k (quadricStructure k F) ∧ IsIntegral (quadricThreefoldIdeal k F).subscheme ∧
      topologicalKrullDim (quadricThreefoldIdeal k F).subscheme = 3 := by
  let J := quadricThreefoldIdeal k F
  let p := projToSpecCoeff k 4
  let s := quadricStructure k F
  letI : Smooth s := hs
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  letI : IsProper s := inferInstanceAs (IsProper (J.subschemeι ≫ p))
  letI : ConnectedSpace J.subscheme := quadricEquation_connected k F hF
  letI : IsIntegral J.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s
  letI : IsVariety k s := {}
  let e := (polynomialComparison k 4).iso
  have he : e.hom ≫ p = (projectiveSpaceOver 4 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 4).toBase
  have hproj : IsProjectiveVariety k s :=
    (isProjectiveVariety_iff k s).2 ⟨inferInstance,
      ⟨4, J.subschemeι ≫ e.inv, inferInstance, by
        rw [Category.assoc, ← he, e.inv_hom_id_assoc]⟩⟩
  letI : SmoothOfRelativeDimension 4 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 4
  letI : Smooth p := SmoothOfRelativeDimension.smooth 4 p
  have hp : RelativeDimension p 4 :=
    relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp) fun x =>
      fiberDimensionAt_eq_of_smoothOfRelativeDimension p 4 x
  have hd : RelativeDimension s 3 :=
    relativeDimension_of_isRelativeEffectiveCartierDivisor p 3 hp J
      ⟨quadricEquation_cartier k F hF, inferInstanceAs (Flat s)⟩
  exact ⟨hproj, inferInstanceAs (IsIntegral J.subscheme), topologicalKrullDim_eq_of_relativeDimension s hd⟩

/-- A closed immersion cutting out the section is isomorphic to its zero scheme over P⁴. -/
theorem quadricPresentation {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 2) (hJ : j.ker = quadricThreefoldIdeal k F) :
    ∃ e : X ≅ (quadricThreefoldIdeal k F).subscheme, e.hom ≫ (quadricThreefoldIdeal k F).subschemeι = j := by
  let J := quadricThreefoldIdeal k F
  have h : J.subschemeι.ker = j.ker := J.ker_subschemeι.trans hJ.symm
  let g := IsClosedImmersion.lift J.subschemeι j h.le
  letI : IsIso g := IsClosedImmersion.isIso_lift J.subschemeι j h
  exact ⟨asIso g, IsClosedImmersion.lift_fac _ _ _⟩

end FanoThreefolds.PanelG
