import FanoThreefolds
import FanoThreefolds.NativeGenusTenExistenceContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusTen.Existence

example : GenusTenExistenceStatement.{u} := genusTenExistenceStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem genusTenExistence_public_expanded :
    ExpandedGenusTenExistenceStatement.{u} := genusTenExistenceStatement_proved.{u}

#check genusTenExistenceStatement_proved.{u}
#check genusTenExistence_public_expanded.{u}
#print ExpandedGenusTenExistenceStatement
#print axioms genusTenExistenceStatement_proved
#print axioms genusTenExistence_public_expanded

end FanoThreefolds.PanelE.GenusTen.Existence
