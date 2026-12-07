import FanoThreefolds.PanelGProjectiveSpaceNumbers
import FanoThreefolds.PanelGProjectiveSpaceRecognition
import FanoThreefolds.DoubleSolidGenerationFinite
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelG

attribute [local instance] doubleSolidTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- The complete system gives a finite flat morphism to polynomial projective space.
The projection formula computes its rank as one. -/
theorem primitiveIndexFourRecognition_proved : PrimitiveIndexFourRecognitionStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ hH _ _ _ ample _ root
  obtain ⟨cube, count, generated⟩ := indexFourLinearSystem s hd H hH ample root
  obtain ⟨π, tri, ⟨pol⟩, _⟩ := doubleSolidCompleteMorphism s H count generated
  let P := DoubleSolidBase k
  let p := projToSpecCoeff k 3
  let L := doubleSolidTwist k 1
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  letI : P.IsSeparated := ⟨by rw [← Limits.terminal.comp_from p]; infer_instance⟩
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsProper (π ≫ p) := by rw [tri]; infer_instance
  letI : IsProper π := IsProper.of_comp π p
  letI : Stacks.Ample.IsInvertibleModule P L := doubleSolidTwistInvertible k 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback π).obj L) := isInvertible_pullbackObj π L
  letI : IsFinite π := isFinite_of_isAmple_tensorPowModule π H
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample) L 1 (by decide)
    (pol ≪≫ (Stacks.Ample.tensorPowModuleOneIso X H).symm)
  have dimP : topologicalKrullDim P = 3 := projectiveThreeSpaceDimension k
  have pullCube : selfIntersectionNumber k s (𝟙 X) 3 hd.le ((Scheme.Modules.pullback π).obj L) = 1 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 hd.le (fun _ => (Scheme.Modules.pullback π).obj L)
      (fun _ => H) (fun _ => ⟨pol⟩)).trans cube
  letI : IsDominant π := by
    by_contra notDominant
    have zero := selfIntersectionNumber_pullback_eq_zero_of_not_isDominant k s p π tri 3
      notDominant (by decide) hd.le dimP L
    omega
  have degreeValue := selfIntersectionNumber_pullback_of_isDominant k s p π tri 3 hd dimP L
  have unitCube := doubleSolidBase_hyperplaneCube k dimP
  change selfIntersectionNumber k p (𝟙 _) 3 dimP.le L = 1 at unitCube
  rw [pullCube, unitCube, mul_one] at degreeValue
  have degree : degreeOver π = 1 := by exact_mod_cast degreeValue.symm
  letI : SmoothOfRelativeDimension 3 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Smooth p := SmoothOfRelativeDimension.smooth (n := 3) (f := p)
  letI : Flat π := doubleSolidFlat_of_finiteDominant s p π (isRegularLocalRing_stalk_of_smooth_over_field s)
    (isRegularLocalRing_stalk_of_smooth_over_field p)
  letI : Stacks.Morphisms.IsFiniteLocallyFree π :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation π).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  have rank := Stacks.Morphisms.isFiniteLocallyFreeOfRank_degreeOver π
  rw [degree] at rank
  letI : IsIso π := (Scheme.Hom.isIso_iff_finrank_eq π).mpr (funext fun y =>
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq π 1).mp rank y)
  exact ⟨asIso π, tri, ⟨pol⟩⟩

theorem indexFourPackage_proved : IndexFourPackage.{u} :=
  ⟨primitiveIndexFourRecognition_proved, projectiveThreeSpaceInvariants_proved,
    projectiveThreeSpaceExistence_proved⟩

end FanoThreefolds.PanelG
