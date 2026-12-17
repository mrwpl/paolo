import FanoThreefolds.NativeGenusSixExistenceContractAudit
import FanoThreefolds.NativeGenusSixExistenceProof

universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence

example : GenusSixExistenceStatement.{u} := genusSixExistenceStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem genusSixExistence_expanded_proved : ExpandedGenusSixExistenceStatement.{u} :=
  genusSixExistenceStatement_proved.{u}

#check genusSixExistenceStatement_proved.{u}
#check genusSixExistence_expanded_proved.{u}
#print axioms genusSixExistenceStatement_proved
#print axioms genusSixExistence_expanded_proved

end FanoThreefolds.PanelE.GenusSix.Existence
