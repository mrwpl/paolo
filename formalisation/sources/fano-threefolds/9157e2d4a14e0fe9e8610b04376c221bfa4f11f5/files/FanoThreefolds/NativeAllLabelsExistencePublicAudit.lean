import FanoThreefolds
import FanoThreefolds.NativeAllLabelsExistenceContractAudit

universe u

namespace FanoThreefolds.PanelF.AllLabelsExistence

example : AllLabelsExistenceStatement.{u} := allLabelsExistenceStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem allLabelsExistence_public_expanded :
    ExpandedAllLabelsExistenceStatement.{u} := allLabelsExistence_contract_eq.{u}.mp allLabelsExistenceStatement_proved.{u}

#check allLabelsExistenceStatement_proved.{u}
#check allLabelsExistence_public_expanded.{u}
#print ExpandedAllLabelsExistenceStatement
#print axioms allLabelsExistenceStatement_proved
#print axioms allLabelsExistence_public_expanded

end FanoThreefolds.PanelF.AllLabelsExistence
