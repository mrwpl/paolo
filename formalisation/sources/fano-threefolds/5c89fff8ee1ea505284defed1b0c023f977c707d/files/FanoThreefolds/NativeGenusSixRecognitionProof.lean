import FanoThreefolds.NativeGenusSixRecognitionFromCone
import FanoThreefolds.NativeGenusSixRecognitionConeFacts

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

/-- The complete anticanonical system identifies the supplied intrinsic
genus-six threefold over its original field with the full intersection of
the Plücker cone, a seven-plane and a quadric. Both ordinary and special
positions of the seven-plane are allowed. -/
theorem genusSixRecognitionStatement_proved : GenusSixRecognitionStatement.{u} :=
  recognition_of_cone.{u} cone_facts.{u}

end FanoThreefolds.PanelE.GenusSixRecognition
