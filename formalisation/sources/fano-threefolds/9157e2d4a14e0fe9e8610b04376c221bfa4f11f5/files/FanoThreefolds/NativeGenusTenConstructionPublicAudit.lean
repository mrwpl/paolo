import FanoThreefolds
import FanoThreefolds.NativeGenusTenConstructionContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusTen

example : GenusTenConstructionStatement.{u} := genusTenConstructionStatement_proved.{u}

theorem genusTenConstruction_public_expanded :
    ExpandedGenusTenConstructionStatement.{u} := genusTenConstructionStatement_proved.{u}

#check genusTenConstructionStatement_proved.{u}
#check genusTenConstruction_public_expanded.{u}
#print ExpandedGenusTenConstructionStatement
#print axioms genusTenConstructionStatement_proved
#print axioms genusTenConstruction_public_expanded

end FanoThreefolds.PanelE.GenusTen
