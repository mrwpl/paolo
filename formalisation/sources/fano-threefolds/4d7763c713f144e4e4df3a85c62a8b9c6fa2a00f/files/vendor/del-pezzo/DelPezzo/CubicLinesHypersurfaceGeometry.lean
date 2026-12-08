import DelPezzo.CubicLinesProposal
import DelPezzo.Definitions
import StacksFrontier.AlgebraicGeometry.Chow.RelativeEffectiveCartierDivisorDimension
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.CohomologyComparison
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.AutomaticProperties
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothConnectedComponents
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.GlobalFunctions
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistCohomologyMonomial
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.CubicLines

variable (k : Type u) [Field k] (F : polyGrading k 3 3)

/-- Structure morphism of the actual zero scheme of the given cubic. -/
noncomputable abbrev cubicStructure :=
  (equationIdeal k F).subschemeι ≫ projToSpecCoeff k 3

/-- The nonzero equation cuts out an effective Cartier divisor in projective space. -/
theorem cubicEquation_cartier (hF : (F : MvPolynomial (Fin 4) k) ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (equationIdeal k F) := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 3) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3)
    (3 : ℤ)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := Proj (polyGrading k 3))
    (twistingSheaf (polyGrading k 3) (3 : ℤ)) (degreeSection (polyGrading k 3) 3 F)
    (degreeSection_ne_zero k 3 3 F hF)

/-- A cubic hypersurface has only constant global functions. This gives connectedness
before applying smoothness to deduce integrality. -/
theorem cubicEquation_connected (hF : (F : MvPolynomial (Fin 4) k) ≠ 0) :
    ConnectedSpace (equationIdeal k F).subscheme := by
  let J := equationIdeal k F
  let s := cubicStructure k F
  obtain ⟨e⟩ := nonempty_structureSheafCohomologyIsoTwistCohomologyZero k 3 0 3
    J.subschemeι F hF (Scheme.IdealSheafData.ker_subschemeι J)
    (isZero_twistCohomology k 3 _ 0 (by omega))
    (isZero_twistCohomology k 3 _ 1 (by omega))
  have hzero : Module.finrank k
      (cohomologyOverField k s (SheafOfModules.unit J.subscheme.ringCatSheaf) 0) = 1 :=
    ((structureSheafCohomologyIsoCohomologyOverField k s 0).symm ≪≫ e ≪≫
      twistCohomologyZeroIsoCoeff k 3).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  letI : Algebra k Γ(J.subscheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  have hglobal : Module.finrank k Γ(J.subscheme, ⊤) = 1 :=
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans hzero
  letI := isIso_globalSections_of_finrank_eq_one s hglobal
  exact connectedSpace_of_isIso_globalSections k s

/-- Every smooth nonzero cubic in polynomial projective three-space is a smooth
projective integral surface over its coefficient field. -/
theorem cubicEquation_surface (hF : (F : MvPolynomial (Fin 4) k) ≠ 0)
    (hs : Smooth (cubicStructure k F)) :
    IsSmoothProjectiveIntegralSurface (cubicStructure k F) := by
  let J := equationIdeal k F
  let p := projToSpecCoeff k 3
  let s := cubicStructure k F
  letI : Smooth s := hs
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  letI : IsProper s := inferInstanceAs (IsProper (J.subschemeι ≫ p))
  letI : ConnectedSpace J.subscheme := cubicEquation_connected k F hF
  letI : IsIntegral J.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s
  letI : AlgebraicGeometry.IsVariety k s := {}
  let e := (polynomialComparison k 3).iso
  have he : e.hom ≫ p = (projectiveSpaceOver 3 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 3).toBase
  have hproj : AlgebraicGeometry.IsProjectiveVariety k s :=
    (AlgebraicGeometry.isProjectiveVariety_iff k s).2 ⟨inferInstance,
      ⟨3, J.subschemeι ≫ e.inv, inferInstance, by
        rw [Category.assoc, ← he, e.inv_hom_id_assoc]⟩⟩
  letI : SmoothOfRelativeDimension 3 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Smooth p := SmoothOfRelativeDimension.smooth 3 p
  have hp : RelativeDimension p 3 :=
    relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp) fun x =>
      fiberDimensionAt_eq_of_smoothOfRelativeDimension p 3 x
  have hd : RelativeDimension s 2 :=
    relativeDimension_of_isRelativeEffectiveCartierDivisor p 2 hp J
      ⟨cubicEquation_cartier k F hF, inferInstanceAs (Flat s)⟩
  exact ⟨hproj, hs, topologicalKrullDim_eq_of_relativeDimension s hd⟩

end DelPezzo.CubicLines
