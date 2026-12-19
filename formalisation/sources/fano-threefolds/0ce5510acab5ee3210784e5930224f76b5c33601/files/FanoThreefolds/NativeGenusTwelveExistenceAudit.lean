import FanoThreefolds.NativeGenusTwelveExistenceProof
import FanoThreefolds.NativeGenusTwelveExistenceContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Existence

example : GenusTwelveExistenceStatement.{u} := genusTwelveExistenceStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem genusTwelveExistence_expanded_proved : ExpandedGenusTwelveExistenceStatement.{u} :=
  genusTwelveExistenceStatement_proved.{u}

#check genusTwelveExistenceStatement_proved.{u}
#check genusTwelveExistence_expanded_proved.{u}
#print axioms genusTwelveExistenceStatement_proved
#print axioms genusTwelveExistence_expanded_proved

end FanoThreefolds.PanelE.GenusTwelve.Existence
