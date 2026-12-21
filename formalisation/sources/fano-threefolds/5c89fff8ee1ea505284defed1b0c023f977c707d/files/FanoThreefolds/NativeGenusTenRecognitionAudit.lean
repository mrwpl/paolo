import FanoThreefolds.NativeGenusTenRecognitionProof
import FanoThreefolds.NativeGenusTenRecognitionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition

example : GenusTenRecognitionStatement.{u} := genusTenRecognitionStatement_proved.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem genusTenRecognition_expanded_proved : ExpandedGenusTenRecognitionStatement.{u} :=
  genusTenRecognition_contract_eq.{u}.mp genusTenRecognitionStatement_proved.{u}

#check genusTenRecognitionStatement_proved.{u}
#check genusTenRecognition_expanded_proved.{u}
#print ExpandedGenusTenRecognitionStatement
#print axioms genusTenRecognitionStatement_proved
#print axioms genusTenRecognition_expanded_proved

end FanoThreefolds.PanelE.GenusTenRecognition
