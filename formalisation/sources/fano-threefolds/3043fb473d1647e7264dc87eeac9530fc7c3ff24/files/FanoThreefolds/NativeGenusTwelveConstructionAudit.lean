import FanoThreefolds.NativeGenusTwelveConstructionProof
import FanoThreefolds.NativeGenusTwelveConstructionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusTwelve

example : GenusTwelveConstructionStatement.{u} := genusTwelveConstructionStatement_proved.{u}

theorem genusTwelveConstruction_expanded_proved :
    ExpandedGenusTwelveConstructionStatement.{u} := genusTwelveConstructionStatement_proved.{u}

#check genusTwelveConstructionStatement_proved.{u}
#check genusTwelveConstruction_expanded_proved.{u}
#print axioms genusTwelveConstructionStatement_proved
#print axioms genusTwelveConstruction_expanded_proved

end FanoThreefolds.PanelE.GenusTwelve
