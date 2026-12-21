import FanoThreefolds.NativeGenusSevenRecognitionSectionEquality

open AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

/-- The complete anticanonical system of the original genus-seven threefold
realizes it as the full codimension-seven linear section of the split spinor
tenfold, with its actual polarization and linear restriction map. -/
theorem genusSevenRecognitionStatement_proved : GenusSevenRecognitionStatement.{u} := by
  apply recognition_of_embedded
  intro k _ _ _ X s proj sm dim v i cl hi
  letI : IsIntegral X := proj.toIsVariety.toIsIntegral
  exact Slice.presentation s dim v i hi

end FanoThreefolds.PanelE.GenusSevenRecognition
