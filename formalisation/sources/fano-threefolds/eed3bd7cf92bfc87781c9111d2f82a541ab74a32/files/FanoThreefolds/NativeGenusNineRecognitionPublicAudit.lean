import FanoThreefolds
import FanoThreefolds.NativeGenusNineRecognitionContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusNineRecognition

example : GenusNineRecognitionStatement.{u} := genusNineRecognitionStatement_proved.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem genusNineRecognition_public_expanded :
    ExpandedGenusNineRecognitionStatement.{u} := genusNineRecognition_contract_eq.{u}.mp genusNineRecognitionStatement_proved.{u}

#check genusNineRecognitionStatement_proved.{u}
#check genusNineRecognition_public_expanded.{u}
#print ExpandedGenusNineRecognitionStatement
#print axioms genusNineRecognitionStatement_proved
#print axioms genusNineRecognition_public_expanded

end FanoThreefolds.PanelE.GenusNineRecognition
