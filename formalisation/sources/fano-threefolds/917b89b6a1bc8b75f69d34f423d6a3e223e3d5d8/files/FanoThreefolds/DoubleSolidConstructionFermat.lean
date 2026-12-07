import FanoThreefolds.DoubleSolidProposal
import FanoThreefolds.CubicGeometry
import MMP.AlgebraicGeometry.Divisor.CyclicCoverCharts
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.FermatQuartic.Smooth

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidCyclicLineInvertible

namespace FanoThreefolds

/-- Every nonzero quartic equation in projective three-space cuts out a
connected, in particular nonempty, scheme over the coefficient field. -/
theorem doubleSolid_quartic_connected {k : Type u} [Field k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0) :
    ConnectedSpace (doubleSolidQuarticIdeal F).subscheme := by
  let J := doubleSolidQuarticIdeal F
  let s := J.subschemeι ≫ projToSpecCoeff k 3
  obtain ⟨e⟩ := nonempty_structureSheafCohomologyIsoTwistCohomologyZero k 3 0 4
    J.subschemeι F hF (Scheme.IdealSheafData.ker_subschemeι J)
    (isZero_twistCohomology k 3 _ 0 (by omega)) (isZero_twistCohomology k 3 _ 1 (by omega))
  have rank : Module.finrank k (cohomologyOverField k s (_root_.SheafOfModules.unit J.subscheme.ringCatSheaf) 0) = 1 :=
    ((structureSheafCohomologyIsoCohomologyOverField k s 0).symm ≪≫ e ≪≫
      twistCohomologyZeroIsoCoeff k 3).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  letI : Algebra k Γ(J.subscheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  letI := isIso_globalSections_of_finrank_eq_one s
    ((finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans rank)
  exact connectedSpace_of_isIso_globalSections k s

/-- The actual cover of the smooth Fermat branch exists over its original field. -/
theorem fermatQuarticDoubleSolidExistenceStatement_proved :
    FermatQuarticDoubleSolidExistenceStatement.{u} := by
  intro k _ _ _
  let F := FermatQuartic.fermatPolynomial k
  have hF : F.val ≠ 0 := FermatQuartic.fermatPolynomial_ne_zero k
  have conn := doubleSolid_quartic_connected F hF
  have πsurj := MMP.Mori.surjective_cyclicCoverToBase (doubleSolidTwist k (-2)) 2
    (doubleSolidQuarticPairing F) (by decide)
  obtain ⟨x⟩ := conn.toNonempty
  obtain ⟨y, _⟩ := πsurj.surj ((doubleSolidQuarticIdeal F).subschemeι x)
  exact ⟨hF, FermatQuartic.smooth_toSpec k, ⟨x⟩, ⟨y⟩⟩

end FanoThreefolds
