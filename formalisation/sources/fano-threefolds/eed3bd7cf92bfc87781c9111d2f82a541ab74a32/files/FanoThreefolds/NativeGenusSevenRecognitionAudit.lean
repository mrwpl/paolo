import FanoThreefolds.NativeGenusSevenRecognitionProof
import FanoThreefolds.NativeGenusSevenRecognitionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

example : GenusSevenRecognitionStatement.{u} := genusSevenRecognitionStatement_proved.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem genusSevenRecognition_expanded_proved : ExpandedGenusSevenRecognitionStatement.{u} :=
  genusSevenRecognition_contract_eq.{u}.mp genusSevenRecognitionStatement_proved.{u}

#check genusSevenRecognitionStatement_proved.{u}
#check genusSevenRecognition_expanded_proved.{u}
#print ExpandedGenusSevenRecognitionStatement
#print axioms genusSevenRecognitionStatement_proved
#print axioms genusSevenRecognition_expanded_proved

end FanoThreefolds.PanelE.GenusSevenRecognition
