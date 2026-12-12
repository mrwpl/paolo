import FanoThreefolds.NativeGenusNineConstructionModel
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.ZeroTwist
import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelE.GenusNine
attribute [local instance] MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance tensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))

noncomputable def twistClass : ℤ →+ X.picardGroup :=
  (Stacks.SheafOfModules.pullbackPicardHom j).comp (Stacks.PicardUFD.twistPicardHom k 13)

theorem twistClass_apply (a : ℤ) :
    twistClass j a = X.picardClass (sectionTwist j a)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (suppliedTwist_invertible j a)) :=
  Stacks.SheafOfModules.pullbackPicardHom_picardClass j _ (Stacks.PicardUFD.isInvertible_twistingSheaf k 13 a)

noncomputable def twistProduct (a b : ℤ) : sectionTwist j a ⊗ sectionTwist j b ≅ sectionTwist j (a+b) :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso j _ _).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso
      (polyGrading k 13) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 13) a b)

noncomputable def twistUnit : sectionTwist j 0 ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullback j).mapIso
    (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 13)) ≪≫
      pullbackObjUnitIsoUnit j

noncomputable def anticanonicalIsoOfTwist
    (e : canonicalBundle (j ≫ projToSpecCoeff k 13) ≅ sectionTwist j (-1)) :
    sheafDual (canonicalBundle (j ≫ projToSpecCoeff k 13)) ≅ sectionTwist j 1 :=
  (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 _ _
    (whiskerRightIso e _ ≪≫ twistProduct j (-1) 1 ≪≫ twistUnit j)).symm

theorem supplied_projective_of_integral [IsClosedImmersion j] [IsIntegral X] :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k 13) := by
  let p := projToSpecCoeff k 13
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 13
  letI : IsVariety k (j ≫ p) := {}
  let e := (polynomialComparison k 13).iso
  have h : e.hom ≫ p = projectiveSpaceOver 13 (Spec (.of k)) ↘ Spec (.of k) :=
    (polynomialComparison k 13).toBase
  exact (isProjectiveVariety_iff k (j ≫ p)).2 ⟨inferInstance, ⟨13, j ≫ e.inv, inferInstance,
    by rw [Category.assoc, ← h, e.inv_hom_id_assoc]⟩⟩

end FanoThreefolds.PanelE.GenusNine
