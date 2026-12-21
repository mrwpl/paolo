import FanoThreefolds.NativeGenusSixRecognitionProof
import FanoThreefolds.NativeGenusSixRecognitionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

example : GenusSixRecognitionStatement.{u} := genusSixRecognitionStatement_proved.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem genusSixRecognition_expanded_proved : ExpandedGenusSixRecognitionStatement.{u} :=
  genusSixRecognition_contract_eq.{u}.mp genusSixRecognitionStatement_proved.{u}

#check genusSixRecognitionStatement_proved.{u}
#check genusSixRecognition_expanded_proved.{u}
#print ExpandedGenusSixRecognitionStatement
#print axioms genusSixRecognitionStatement_proved
#print axioms genusSixRecognition_expanded_proved

end FanoThreefolds.PanelE.GenusSixRecognition
