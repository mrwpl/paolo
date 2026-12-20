import FanoThreefolds
import FanoThreefolds.NativeGenusSevenRecognitionContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusSevenRecognition

example : GenusSevenRecognitionStatement.{u} := genusSevenRecognitionStatement_proved.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem genusSevenRecognition_public_expanded :
    ExpandedGenusSevenRecognitionStatement.{u} := genusSevenRecognition_contract_eq.{u}.mp genusSevenRecognitionStatement_proved.{u}

#check genusSevenRecognitionStatement_proved.{u}
#check genusSevenRecognition_public_expanded.{u}
#print ExpandedGenusSevenRecognitionStatement
#print axioms genusSevenRecognitionStatement_proved
#print axioms genusSevenRecognition_public_expanded

end FanoThreefolds.PanelE.GenusSevenRecognition
