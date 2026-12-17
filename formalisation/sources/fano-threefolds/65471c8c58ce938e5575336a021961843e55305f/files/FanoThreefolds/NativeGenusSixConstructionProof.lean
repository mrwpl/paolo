import FanoThreefolds.NativeGenusSixConstructionIdentification
import FanoThreefolds.NativeGenusSixConstructionOrdinaryCase
import FanoThreefolds.NativeGenusSixConstructionSpecialCase

open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds.PanelE.GenusSix

/-- Every smooth three-dimensional intersection in the supplied cone model
has the stated intrinsic genus-six invariants over its original field,
whether or not its linear space contains the vertex. -/
theorem genusSixConstructionStatement_proved : GenusSixConstructionStatement.{u} := by
  intro k _ _ _ X s j _ L Q ind overField image smooth dim
  letI : Smooth s := smooth
  refine ⟨suppliedIdentification_of_kernel s j L Q overField image, ?_⟩
  by_cases inPlane : Vertex.point k ∈ (linearIdeal L).support
  · exact special_modelConclusion s j L Q ind overField image dim inPlane
  · exact ordinary_modelConclusion s j L Q ind overField image dim inPlane

end FanoThreefolds.PanelE.GenusSix
