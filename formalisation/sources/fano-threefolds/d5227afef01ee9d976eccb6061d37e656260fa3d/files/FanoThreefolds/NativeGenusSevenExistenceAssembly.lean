import FanoThreefolds.NativeGenusSevenExistenceTarget
import FanoThreefolds.NativeGenusSevenExistenceGeometricLocus

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Apply the construction theorem on each geometric fibre of the verified
coefficient open, using its actual closed immersion into half-spin projective space. -/
theorem genusSevenExistence_of_construction (construct : GenusSevenConstructionStatement.{u}) :
    GenusSevenExistenceStatement.{u} := by
  refine ⟨by simp [Index], ?_⟩
  intro k _ _ _
  obtain ⟨rational, fibres⟩ := coefficientOpen_geometry k
  refine ⟨coefficientOpen k, rational, ?_⟩
  intro K _ _ _ _ L mem
  obtain ⟨lin, ne, dim, sm⟩ := fibres K L mem
  let I := sectionIdeal L
  letI : SmoothOfRelativeDimension 3 (I.subschemeι ≫ projToSpecCoeff K 15) := sm
  have model : ModelConclusion I.subschemeι :=
    construct K I.subscheme I.subschemeι L lin (Scheme.IdealSheafData.ker_subschemeι I)
      (SmoothOfRelativeDimension.smooth 3 (I.subschemeι ≫ projToSpecCoeff K 15)) dim
  exact ⟨lin, ne, dim, sm, model⟩

end FanoThreefolds.PanelE.GenusSeven.Existence

