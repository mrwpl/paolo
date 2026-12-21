import FanoThreefolds.NativeAllLabelsExistenceProof
import FanoThreefolds.NativeAllLabelsExistenceContractAudit

universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence

example : AllLabelsExistenceStatement.{u} := allLabelsExistenceStatement_proved.{u}

theorem allLabelsExistence_expanded_proved : ExpandedAllLabelsExistenceStatement.{u} :=
  allLabelsExistence_contract_eq.{u}.mp allLabelsExistenceStatement_proved.{u}

#check allLabelsExistenceStatement_proved.{u}
#check allLabelsExistence_expanded_proved.{u}
#print axioms allLabelsExistenceStatement_proved
#print axioms allLabelsExistence_expanded_proved

end FanoThreefolds.PanelF.AllLabelsExistence
