import FanoThreefolds.NativeGenusTenConstructionProof
import FanoThreefolds.NativeGenusTenConstructionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusTen

example : GenusTenConstructionStatement.{u} := genusTenConstructionStatement_proved.{u}

theorem genusTenConstruction_expanded_proved :
    ExpandedGenusTenConstructionStatement.{u} := genusTenConstructionStatement_proved.{u}

#check genusTenConstructionStatement_proved.{u}
#check genusTenConstruction_expanded_proved.{u}
#print axioms genusTenConstructionStatement_proved
#print axioms genusTenConstruction_expanded_proved

end FanoThreefolds.PanelE.GenusTen
