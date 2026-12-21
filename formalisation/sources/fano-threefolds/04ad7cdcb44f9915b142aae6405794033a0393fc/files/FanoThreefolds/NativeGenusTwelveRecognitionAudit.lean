import FanoThreefolds.NativeGenusTwelveRecognitionProof
import FanoThreefolds.NativeGenusTwelveRecognitionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

example : GenusTwelveRecognitionStatement.{u} := genusTwelveRecognitionStatement_proved.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem genusTwelveRecognition_expanded_proved : ExpandedGenusTwelveRecognitionStatement.{u} :=
  genusTwelveRecognition_contract_eq.{u}.mp genusTwelveRecognitionStatement_proved.{u}

#check genusTwelveRecognitionStatement_proved.{u}
#check genusTwelveRecognition_expanded_proved.{u}
#print ExpandedGenusTwelveRecognitionStatement
#print axioms genusTwelveRecognitionStatement_proved
#print axioms genusTwelveRecognition_expanded_proved

end FanoThreefolds.PanelE.GenusTwelveRecognition
