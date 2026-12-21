import FanoThreefolds
import FanoThreefolds.NativeGenusSixExistenceContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusSix.Existence

example : GenusSixExistenceStatement.{u} := genusSixExistenceStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem genusSixExistence_public_expanded :
    ExpandedGenusSixExistenceStatement.{u} := genusSixExistenceStatement_proved.{u}

#check genusSixExistenceStatement_proved.{u}
#check genusSixExistence_public_expanded.{u}
#print ExpandedGenusSixExistenceStatement
#print axioms genusSixExistenceStatement_proved
#print axioms genusSixExistence_public_expanded

end FanoThreefolds.PanelE.GenusSix.Existence
