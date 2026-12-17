import FanoThreefolds.NativeConnectedFamiliesProof
import FanoThreefolds.NativeConnectedFamiliesContractAudit

universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies

example : ConnectedFamiliesStatement.{u} := connectedFamiliesStatement_proved.{u}

theorem connectedFamilies_expanded_proved : ExpandedConnectedFamiliesStatement.{u} :=
  connectedFamilies_contract_eq.{u}.mp connectedFamiliesStatement_proved.{u}

#check connectedFamiliesStatement_proved.{u}
#check connectedFamilies_expanded_proved.{u}
#print axioms connectedFamiliesStatement_proved
#print axioms connectedFamilies_expanded_proved

end FanoThreefolds.PanelF.ConnectedFamilies
