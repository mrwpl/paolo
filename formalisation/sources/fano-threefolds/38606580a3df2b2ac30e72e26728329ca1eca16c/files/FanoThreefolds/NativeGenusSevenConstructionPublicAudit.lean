import FanoThreefolds
import FanoThreefolds.NativeGenusSevenConstructionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusSeven

example : GenusSevenConstructionStatement.{u} := genusSevenConstructionStatement_proved.{u}

/-- Independent check on the supplied scheme, its seven hyperplanes, and the ten Cartan equations. -/
theorem genusSevenConstruction_public_expanded : ExpandedGenusSevenConstructionStatement.{u} :=
  genusSevenConstructionStatement_proved.{u}

#check genusSevenConstructionStatement_proved.{u}
#check genusSevenConstruction_public_expanded.{u}
#print ExpandedGenusSevenConstructionStatement
#print axioms genusSevenConstructionStatement_proved
#print axioms genusSevenConstruction_public_expanded
#check Orthogonal.spinorIdeal_identifies_positive_orthogonal_grassmannian.{u}
#print axioms Orthogonal.spinorIdeal_identifies_positive_orthogonal_grassmannian

end FanoThreefolds.PanelE.GenusSeven
