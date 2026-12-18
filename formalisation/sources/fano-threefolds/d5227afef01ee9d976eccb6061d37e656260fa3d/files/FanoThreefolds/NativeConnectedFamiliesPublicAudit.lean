import FanoThreefolds
import FanoThreefolds.NativeConnectedFamiliesContractAudit

universe u

namespace FanoThreefolds.PanelF.ConnectedFamilies

example : ConnectedFamiliesStatement.{u} := connectedFamiliesStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem connectedFamilies_public_expanded :
    ExpandedConnectedFamiliesStatement.{u} := connectedFamilies_contract_eq.{u}.mp connectedFamiliesStatement_proved.{u}

#check connectedFamiliesStatement_proved.{u}
#check connectedFamilies_public_expanded.{u}
#print ExpandedConnectedFamiliesStatement
#print axioms connectedFamiliesStatement_proved
#print axioms connectedFamilies_public_expanded

end FanoThreefolds.PanelF.ConnectedFamilies
