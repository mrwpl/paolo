import FanoThreefolds.NativeIndexOneRecognitionProof
import FanoThreefolds.NativeIndexOneRecognitionContractAudit

universe u

namespace FanoThreefolds.PanelE.IndexOneRecognition

example : IndexOneRecognitionStatement.{u} := indexOneRecognitionStatement_proved.{u}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem indexOneRecognition_expanded_proved : ExpandedIndexOneRecognitionStatement.{u} :=
  indexOneRecognition_contract_eq.{u}.mp indexOneRecognitionStatement_proved.{u}

#check indexOneRecognitionStatement_proved.{u}
#check indexOneRecognition_expanded_proved.{u}
#print ExpandedIndexOneRecognitionStatement
#print axioms indexOneRecognitionStatement_proved
#print axioms indexOneRecognition_expanded_proved

end FanoThreefolds.PanelE.IndexOneRecognition
