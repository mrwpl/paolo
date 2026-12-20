import FanoThreefolds.NativeGenusBoundProof
import FanoThreefolds.NativeGenusBoundContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusBound

theorem genusBound_expanded_proved : ExpandedGenusBoundStatement.{u} :=
  genusBound_contract_eq.{u}.mp genusBoundStatement_proved.{u}

#check (genusBoundStatement_proved.{u} : GenusBoundStatement.{u})
#check (genusBound_expanded_proved.{u} : ExpandedGenusBoundStatement.{u})
#print axioms genusBoundStatement_proved
#print axioms genusBound_expanded_proved

end FanoThreefolds.PanelE.GenusBound
