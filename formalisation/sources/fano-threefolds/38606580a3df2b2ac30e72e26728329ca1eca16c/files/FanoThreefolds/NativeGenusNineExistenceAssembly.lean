import FanoThreefolds.NativeGenusNineExistenceGeometricLocus

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Apply the construction theorem on each geometric fibre of the verified
coefficient open, using its actual closed immersion into primitive Plücker space. -/
theorem genusNineExistence_of_construction (construct : GenusNineConstructionStatement.{u}) :
    GenusNineExistenceStatement.{u} := by
  refine ⟨by simp [Index], ?_⟩
  intro k _ _ _
  obtain ⟨rational, fibres⟩ := coefficientOpen_geometry k
  refine ⟨coefficientOpen k, rational, ?_⟩
  intro K _ _ _ _ L mem
  obtain ⟨lin, ne, dim, sm⟩ := fibres K L mem
  let I := sectionIdeal K L
  letI : SmoothOfRelativeDimension 3 (I.subschemeι ≫ projToSpecCoeff K 13) := sm
  have model : ModelConclusion I.subschemeι :=
    construct K I.subscheme I.subschemeι L lin (Scheme.IdealSheafData.ker_subschemeι I)
      (SmoothOfRelativeDimension.smooth 3 (I.subschemeι ≫ projToSpecCoeff K 13)) dim
  exact ⟨lin, ne, dim, sm, model⟩

end FanoThreefolds.PanelE.GenusNine.Existence

