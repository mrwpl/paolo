import FanoThreefolds.NativeGenusNineRecognitionIntrinsicCoordinates
import FanoThreefolds.NativeGenusNineRecognitionSectionEquality

open AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition

/-- The complete anticanonical embedding over the given field realizes an
intrinsic genus-nine threefold as a scheme-theoretic codimension-three
linear section of the primitive Plücker Lagrangian Grassmannian. -/
theorem genusNineRecognitionStatement_proved : GenusNineRecognitionStatement.{u} := by
  apply recognition_of_embedded
  intro k _ _ _ X s proj sm dim v i cl hi
  letI : IsIntegral X := proj.toIsVariety.toIsIntegral
  exact Slice.section_equality s dim v i hi (intrinsic_coordinates s dim v i hi)

end FanoThreefolds.PanelE.GenusNineRecognition
