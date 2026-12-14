import FanoThreefolds
import FanoThreefolds.NativeGenusNineConstructionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusNine

example : GenusNineConstructionStatement.{u} := genusNineConstructionStatement_proved.{u}

/-- Check the separately written polynomial Plücker presentation on the supplied source. -/
theorem genusNineConstruction_public_expanded : ExpandedGenusNineConstructionStatement.{u} :=
  genusNineConstructionStatement_proved.{u}

#check genusNineConstructionStatement_proved.{u}
#check genusNineConstruction_public_expanded.{u}
#print ExpandedGenusNineConstructionStatement
#print axioms genusNineConstructionStatement_proved
#print axioms genusNineConstruction_public_expanded

end FanoThreefolds.PanelE.GenusNine
