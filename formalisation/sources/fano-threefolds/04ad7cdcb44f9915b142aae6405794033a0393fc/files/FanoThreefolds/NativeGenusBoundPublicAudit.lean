import FanoThreefolds
import FanoThreefolds.NativeGenusBoundContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusBound

example : GenusBoundStatement.{u} := genusBoundStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem genusBound_public_expanded :
    ExpandedGenusBoundStatement.{u} := genusBound_contract_eq.{u}.mp genusBoundStatement_proved.{u}

#check genusBoundStatement_proved.{u}
#check genusBound_public_expanded.{u}
#print ExpandedGenusBoundStatement
#print axioms genusBoundStatement_proved
#print axioms genusBound_public_expanded

end FanoThreefolds.PanelE.GenusBound
