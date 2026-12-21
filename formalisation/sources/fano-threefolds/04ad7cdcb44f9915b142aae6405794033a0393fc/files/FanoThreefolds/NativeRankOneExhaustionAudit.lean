import FanoThreefolds.NativeRankOneExhaustionProof
import FanoThreefolds.NativeRankOneExhaustionContractAudit

universe u
namespace FanoThreefolds.PanelF.RankOneExhaustion

example : RankOneExhaustionStatement.{u} := rankOneExhaustionStatement_proved.{u}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem rankOneExhaustion_expanded_proved : ExpandedRankOneExhaustionStatement.{u} :=
  rankOneExhaustion_contract_eq.{u}.mp rankOneExhaustionStatement_proved.{u}

#check rankOneExhaustionStatement_proved.{u}
#check rankOneExhaustion_expanded_proved.{u}
#print ExpandedRankOneExhaustionStatement
#print axioms rankOneExhaustionStatement_proved
#print axioms rankOneExhaustion_expanded_proved

end FanoThreefolds.PanelF.RankOneExhaustion
