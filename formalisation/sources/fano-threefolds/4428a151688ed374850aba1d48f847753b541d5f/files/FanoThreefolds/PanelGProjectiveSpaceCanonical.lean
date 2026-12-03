import FanoThreefolds.PanelGProjectiveSpaceGeometry
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.CanonicalSheaf

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelG

@[instance_reducible] noncomputable local instance canonicalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable (k : Type u) [Field k]

noncomputable def projectiveThreeSpaceCanonicalIso :
    canonicalBundle (projToSpecCoeff k 3) ≅ doubleSolidTwist k (-4) :=
  Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 3

attribute [local instance] doubleSolidTwistInvertible

noncomputable def projectiveThreeSpaceAnticanonicalPower :
    sheafDual (canonicalBundle (projToSpecCoeff k 3)) ≅
      Stacks.Ample.tensorPowModule (DoubleSolidBase k) (doubleSolidTwist k 1) 4 := by
  let P := DoubleSolidBase k
  let G := polyGrading k 3
  let T := doubleSolidTwist k
  let W := canonicalBundle (projToSpecCoeff k 3)
  letI : SmoothOfRelativeDimension 3 (projToSpecCoeff k 3) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ W).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms _ 3)
  let cancel : W ⊗ T 4 ≅ 𝟙_ P.Modules := whiskerRightIso (projectiveThreeSpaceCanonicalIso k) _ ≪≫
    AlgebraicGeometry.ProjectiveSpectrum.Proj.twistTensorIsoTwist G
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) (-4) 4 0 (by decide) ≪≫
    Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit G
  let power := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    G (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3) 4
  exact (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf P.presheaf P.ringCatSheaf.2
    W (T 4) cancel).symm ≪≫ power.some.symm

end FanoThreefolds.PanelG
