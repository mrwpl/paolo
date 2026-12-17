import FanoThreefolds.NativeGenusSixConstructionProof
import FanoThreefolds.NativeGenusSixConstructionContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusSix

example : GenusSixConstructionStatement.{u} := genusSixConstructionStatement_proved.{u}

theorem genusSixConstruction_expanded_proved :
    ExpandedGenusSixConstructionStatement.{u} := genusSixConstructionStatement_proved.{u}

#check genusSixConstructionStatement_proved.{u}
#check genusSixConstruction_expanded_proved.{u}
#print ExpandedGenusSixConstructionStatement
#print axioms genusSixConstructionStatement_proved
#print axioms genusSixConstruction_expanded_proved

end FanoThreefolds.PanelE.GenusSix
