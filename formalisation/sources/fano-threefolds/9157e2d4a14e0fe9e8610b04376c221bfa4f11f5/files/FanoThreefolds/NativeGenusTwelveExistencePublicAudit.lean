import FanoThreefolds
import FanoThreefolds.NativeGenusTwelveExistenceContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusTwelve.Existence

example : GenusTwelveExistenceStatement.{u} := genusTwelveExistenceStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem genusTwelveExistence_public_expanded :
    ExpandedGenusTwelveExistenceStatement.{u} := genusTwelveExistenceStatement_proved.{u}

#check genusTwelveExistenceStatement_proved.{u}
#check genusTwelveExistence_public_expanded.{u}
#print ExpandedGenusTwelveExistenceStatement
#print axioms genusTwelveExistenceStatement_proved
#print axioms genusTwelveExistence_public_expanded

end FanoThreefolds.PanelE.GenusTwelve.Existence
