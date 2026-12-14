import FanoThreefolds.PanelGProjectiveSpaceTarget
import FanoThreefolds.DoubleSolidGenerationDegree
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)

universe u
namespace FanoThreefolds.PanelG

variable (k : Type u) [Field k]

theorem projectiveThreeSpaceDimension : topologicalKrullDim (DoubleSolidBase k) = 3 :=
  Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 4) (by decide)

theorem projectiveThreeSpaceVariety : IsProjectiveVariety k (projToSpecCoeff k 3) := by
  let S := Spec (.of k)
  let P := DoubleSolidBase k
  let p := projToSpecCoeff k 3
  let e := (polynomialComparison k 3).iso
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : IsVariety k p := {}
  have tri : e.hom ≫ p = (projectiveSpaceOver 3 S ↘ S) := (polynomialComparison k 3).toBase
  exact (isProjectiveVariety_iff k p).2 ⟨inferInstance,
    ⟨3, e.inv, inferInstance, (congrArg (e.inv ≫ ·) tri.symm).trans (e.inv_hom_id_assoc p)⟩⟩

end FanoThreefolds.PanelG
