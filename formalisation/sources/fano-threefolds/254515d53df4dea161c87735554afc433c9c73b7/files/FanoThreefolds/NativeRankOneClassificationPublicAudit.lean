import FanoThreefolds
import FanoThreefolds.NativeRankOneClassificationContractAudit

universe u

namespace FanoThreefolds.PanelF.RankOneClassification

example : RankOneClassificationStatement.{u} := rankOneClassificationStatement_proved.{u}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem rankOneClassification_public_expanded :
    ExpandedRankOneClassificationStatement.{u} := rankOneClassification_contract_eq.{u}.mp rankOneClassificationStatement_proved.{u}

#check rankOneClassificationStatement_proved.{u}
#check rankOneClassification_public_expanded.{u}
#print ExpandedRankOneClassificationStatement
#print axioms rankOneClassificationStatement_proved
#print axioms rankOneClassification_public_expanded

end FanoThreefolds.PanelF.RankOneClassification
