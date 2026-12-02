import DelPezzo.BlowupCriterionProposal
import DelPezzo.Cohomology
import DelPezzo.BicanonicalVanishing
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.CanonicalSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf twistNegTensorIsoUnit)

universe u

namespace DelPezzo.BlowupCriterion

variable (k : Type u) [Field k]

/-- The canonical bundle of the polynomial plane is the twist of degree minus three. -/
noncomputable def planeCanonicalIsoTwist :
    canonicalBundle (projToSpecCoeff k 2) ≅ twistingSheaf (polyGrading k 2) (-3) :=
  Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 2

/-- Dualising the canonical comparison identifies the actual anticanonical bundle with O(3). -/
noncomputable def planeAnticanonicalIsoTwist :
    anticanonicalBundle (projToSpecCoeff k 2) ≅ twistingSheaf (polyGrading k 2) 3 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let w := canonicalBundle (projToSpecCoeff k 2)
  let L := twistingSheaf (polyGrading k 2) 3
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} P.sheaf
  let pair : (T.obj w).obj L ≅ SheafOfModules.unit P.ringCatSheaf :=
    (T.mapIso (planeCanonicalIsoTwist k)).app L ≪≫ twistNegTensorIsoUnit (polyGrading k 2)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) k) 3
  exact (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    P.presheaf P.ringCatSheaf.2 w L pair).symm

theorem planeIntrinsicAnticanonicalAmple : IntrinsicAnticanonicalAmple (projToSpecCoeff k 2) := by
  let G := polyGrading k 2
  let s := projToSpecCoeff k 2
  have hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hP.1
  letI : Smooth s := hP.2.1
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj G) := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal (AlgebraicGeometry.Proj G) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
  letI : CompactSpace (AlgebraicGeometry.Proj G) := QuasiCompact.compactSpace_of_compactSpace s
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 2
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj G) (twistingSheaf G n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cov n
  letI hw := invertible_of_iso (X := AlgebraicGeometry.Proj G) (planeCanonicalIsoTwist k).symm
  letI ha := invertible_of_iso (X := AlgebraicGeometry.Proj G) (planeAnticanonicalIsoTwist k).symm
  obtain ⟨e⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf G cov 3
  letI := invertible_of_iso (X := AlgebraicGeometry.Proj G) e.symm
  have hpow := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := AlgebraicGeometry.Proj G) (twistingSheaf G 1)
    3 (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 2)
  exact ⟨hw, ha, (stacks_isAmple_iff_of_iso (X := AlgebraicGeometry.Proj G) (planeAnticanonicalIsoTwist k)).2
    ((stacks_isAmple_iff_of_iso (X := AlgebraicGeometry.Proj G) e).1 hpow)⟩

/-- The plane supplies the two vanishings used by the existing smooth-surface intersection API. -/
noncomputable abbrev polynomialPlaneSurface [IsAlgClosed k] [CharZero k] : CastelnuovoSurface k := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let s := projToSpecCoeff k 2
  have hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hP.1
  letI : Smooth s := hP.2.1
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal P := isNormal_of_isRegular P (isRegular_of_smooth_over_field s)
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace s
  have ha := (surface_anticanonical_iff_intrinsic s hP).2 (planeIntrinsicAnticanonicalAmple k)
  exact ⟨P, s, hP, (cohomologyStatement_proved k P s hP ha).1 1 (by decide),
    bicanonicalVanishingStatement_proved k P s hP ha⟩

end DelPezzo.BlowupCriterion
