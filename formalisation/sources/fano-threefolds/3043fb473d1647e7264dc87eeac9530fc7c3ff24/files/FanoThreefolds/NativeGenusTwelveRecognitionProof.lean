import FanoThreefolds.NativeGenusTwelveRecognitionEquality
import FanoThreefolds.NativeGenusTwelveRecognitionIntrinsic

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

/-- The complete anticanonical system identifies the supplied intrinsic
threefold over the original field with the full common isotropic scheme
of a geometrically rank-six alternating net on seven coordinates. -/
theorem genusTwelveRecognitionStatement_proved : GenusTwelveRecognitionStatement.{u} := by
  apply recognition_of_embedded
  intro k _ _ _ X s proj sm dim v i cl ci
  letI : IsIntegral X := proj.toIsVariety.toIsIntegral
  exact presentation_of_embedded s dim v i ci

end FanoThreefolds.PanelE.GenusTwelveRecognition
