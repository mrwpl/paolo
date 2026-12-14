import FanoThreefolds.QuadricsConstructionSecondCut
import FanoThreefolds.CubicPicardAmbient
import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

/-- A closed immersion is finite, hence locally of finite type. -/
theorem quadrics_cut_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y) [h : IsClosedImmersion f] :
    LocallyOfFiniteType f :=
  ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).1
    ((IsClosedImmersion.iff_isFinite_and_mono f).1 h).1).2

theorem quadrics_five_locallyOfFiniteType (k : Type u) [Field k] :
    LocallyOfFiniteType (projToSpecCoeff k 5) := by
  letI : IsProper (projToSpecCoeff k 5) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 5
  infer_instance

theorem quadrics_first_cartier {k : Type u} [Field k] (F : polyGrading k 5 2) (hF : F.val ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (quadricIdeal k F) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 5
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) (2 : ℤ)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := P)
    (twistingSheaf (polyGrading k 5) (2 : ℤ)) (degreeSection (polyGrading k 5) 2 F)
    (degreeSection_ne_zero k 5 2 F hF)

/-- Every nonzero projective quadric in five-space has pure relative dimension four. -/
theorem quadrics_first_relativeDimension {k : Type u} [Field k] (F : polyGrading k 5 2)
    (hF : F.val ≠ 0) :
    @RelativeDimension _ _ ((quadricIdeal k F).subschemeι ≫ projToSpecCoeff k 5)
      (@locallyOfFiniteType_comp _ _ _ _ _ (quadrics_cut_locallyOfFiniteType _) (quadrics_five_locallyOfFiniteType k)) 4 := by
  let Q := quadricIdeal k F
  let p := projToSpecCoeff k 5
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 5
  letI : LocallyOfFiniteType p := quadrics_five_locallyOfFiniteType k
  letI : LocallyOfFiniteType Q.subschemeι := quadrics_cut_locallyOfFiniteType _
  letI : SmoothOfRelativeDimension 5 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 5
  letI : Smooth p := SmoothOfRelativeDimension.smooth 5 p
  have dim : RelativeDimension p 5 :=
    relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp)
      (fun x => fiberDimensionAt_eq_of_smoothOfRelativeDimension p 5 x)
  exact relativeDimension_of_isRelativeEffectiveCartierDivisor p 4 dim Q ⟨quadrics_first_cartier F hF,
    flat_of_isField_stalk _ (fun x => isField_stalk_Spec_field k ((Q.subschemeι ≫ p) x))⟩

/-- Global functions on the first quadric give connectedness even for a singular quadric. -/
theorem quadrics_first_connected {k : Type u} [Field k] (F : polyGrading k 5 2) (hF : F.val ≠ 0) :
    ConnectedSpace (quadricIdeal k F).subscheme := by
  let Q := quadricIdeal k F
  let s := Q.subschemeι ≫ projToSpecCoeff k 5
  obtain ⟨e⟩ := nonempty_structureSheafCohomologyIsoTwistCohomologyZero k 5 0 2
    Q.subschemeι F hF (Scheme.IdealSheafData.ker_subschemeι Q)
    (isZero_twistCohomology k 5 _ 0 (by omega)) (isZero_twistCohomology k 5 _ 1 (by omega))
  have rank : Module.finrank k (cohomologyOverField k s (_root_.SheafOfModules.unit Q.subscheme.ringCatSheaf) 0) = 1 :=
    ((structureSheafCohomologyIsoCohomologyOverField k s 0).symm ≪≫ e ≪≫
      twistCohomologyZeroIsoCoeff k 5).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  letI : Algebra k Γ(Q.subscheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  letI := isIso_globalSections_of_finrank_eq_one s
    ((finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans rank)
  exact connectedSpace_of_isIso_globalSections k s

end FanoThreefolds
