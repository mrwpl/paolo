import FanoThreefolds.NativeGenusTenExistenceProof
import FanoThreefolds.NativeGenusTenExistenceContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusTen.Existence

example : GenusTenExistenceStatement.{u} := genusTenExistenceStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem genusTenExistence_expanded_proved : ExpandedGenusTenExistenceStatement.{u} :=
  genusTenExistenceStatement_proved.{u}

#check genusTenExistenceStatement_proved.{u}
#check genusTenExistence_expanded_proved.{u}
#print axioms genusTenExistenceStatement_proved
#print axioms genusTenExistence_expanded_proved

end FanoThreefolds.PanelE.GenusTen.Existence
