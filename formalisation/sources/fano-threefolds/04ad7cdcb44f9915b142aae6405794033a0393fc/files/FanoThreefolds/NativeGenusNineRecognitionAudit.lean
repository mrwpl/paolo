import FanoThreefolds.NativeGenusNineRecognitionProof
import FanoThreefolds.NativeGenusNineRecognitionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition

example : GenusNineRecognitionStatement.{u} := genusNineRecognitionStatement_proved.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem genusNineRecognition_expanded_proved : ExpandedGenusNineRecognitionStatement.{u} :=
  genusNineRecognition_contract_eq.{u}.mp genusNineRecognitionStatement_proved.{u}

#check genusNineRecognitionStatement_proved.{u}
#check genusNineRecognition_expanded_proved.{u}
#print ExpandedGenusNineRecognitionStatement
#print axioms genusNineRecognitionStatement_proved
#print axioms genusNineRecognition_expanded_proved

end FanoThreefolds.PanelE.GenusNineRecognition
