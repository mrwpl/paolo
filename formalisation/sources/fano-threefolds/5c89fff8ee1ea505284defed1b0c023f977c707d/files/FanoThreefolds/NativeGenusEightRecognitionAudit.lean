import FanoThreefolds.NativeGenusEightRecognitionProof
import FanoThreefolds.NativeGenusEightRecognitionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

example : GenusEightRecognitionStatement.{u} := genusEightRecognitionStatement_proved.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem genusEightRecognition_expanded_proved : ExpandedGenusEightRecognitionStatement.{u} :=
  genusEightRecognition_contract_eq.{u}.mp genusEightRecognitionStatement_proved.{u}

#check genusEightRecognitionStatement_proved.{u}
#check genusEightRecognition_expanded_proved.{u}
#print ExpandedGenusEightRecognitionStatement
#print axioms genusEightRecognitionStatement_proved
#print axioms genusEightRecognition_expanded_proved


end FanoThreefolds.PanelE.GenusEightRecognition
