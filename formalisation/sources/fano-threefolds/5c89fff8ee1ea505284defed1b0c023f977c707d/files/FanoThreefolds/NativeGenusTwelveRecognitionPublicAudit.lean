import FanoThreefolds
import FanoThreefolds.NativeGenusTwelveRecognitionContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusTwelveRecognition

example : GenusTwelveRecognitionStatement.{u} := genusTwelveRecognitionStatement_proved.{u}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem genusTwelveRecognition_public_expanded :
    ExpandedGenusTwelveRecognitionStatement.{u} := genusTwelveRecognition_contract_eq.{u}.mp genusTwelveRecognitionStatement_proved.{u}

#check genusTwelveRecognitionStatement_proved.{u}
#check genusTwelveRecognition_public_expanded.{u}
#print ExpandedGenusTwelveRecognitionStatement
#print axioms genusTwelveRecognitionStatement_proved
#print axioms genusTwelveRecognition_public_expanded

end FanoThreefolds.PanelE.GenusTwelveRecognition
