import FanoThreefolds
import FanoThreefolds.NativeIndexOneRecognitionContractAudit

universe u

namespace FanoThreefolds.PanelE.IndexOneRecognition

example : IndexOneRecognitionStatement.{u} := indexOneRecognitionStatement_proved.{u}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem indexOneRecognition_public_expanded :
    ExpandedIndexOneRecognitionStatement.{u} := indexOneRecognition_contract_eq.{u}.mp indexOneRecognitionStatement_proved.{u}

#check indexOneRecognitionStatement_proved.{u}
#check indexOneRecognition_public_expanded.{u}
#print ExpandedIndexOneRecognitionStatement
#print axioms indexOneRecognitionStatement_proved
#print axioms indexOneRecognition_public_expanded

end FanoThreefolds.PanelE.IndexOneRecognition
