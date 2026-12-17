import FanoThreefolds
import FanoThreefolds.NativeGenusTwelveConstructionContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusTwelve

example : GenusTwelveConstructionStatement.{u} := genusTwelveConstructionStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem genusTwelveConstruction_public_expanded :
    ExpandedGenusTwelveConstructionStatement.{u} := genusTwelveConstructionStatement_proved.{u}

#check genusTwelveConstructionStatement_proved.{u}
#check genusTwelveConstruction_public_expanded.{u}
#print ExpandedGenusTwelveConstructionStatement
#print axioms genusTwelveConstructionStatement_proved
#print axioms genusTwelveConstruction_public_expanded

end FanoThreefolds.PanelE.GenusTwelve
