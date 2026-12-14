import FanoThreefolds
import FanoThreefolds.NativeGenusSixConstructionContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusSix

example : GenusSixConstructionStatement.{u} := genusSixConstructionStatement_proved.{u}

theorem genusSixConstruction_public_expanded :
    ExpandedGenusSixConstructionStatement.{u} := genusSixConstructionStatement_proved.{u}

#check genusSixConstructionStatement_proved.{u}
#check genusSixConstruction_public_expanded.{u}
#print ExpandedGenusSixConstructionStatement
#print axioms genusSixConstructionStatement_proved
#print axioms genusSixConstruction_public_expanded

end FanoThreefolds.PanelE.GenusSix
