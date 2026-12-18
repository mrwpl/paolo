import FanoThreefolds.NativeGenusTenRecognitionSectionEquality

open AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition

/-- The complete anticanonical system of the original genus-ten threefold
realizes it as the full codimension-two linear section of the split adjoint
fivefold, with its actual polarization and linear restriction map. -/
theorem genusTenRecognitionStatement_proved : GenusTenRecognitionStatement.{u} := by
  apply recognition_of_embedded
  intro k _ _ _ X s proj sm dim v i cl hi
  letI : IsIntegral X := proj.toIsVariety.toIsIntegral
  exact Slice.presentation s dim v i hi

end FanoThreefolds.PanelE.GenusTenRecognition
