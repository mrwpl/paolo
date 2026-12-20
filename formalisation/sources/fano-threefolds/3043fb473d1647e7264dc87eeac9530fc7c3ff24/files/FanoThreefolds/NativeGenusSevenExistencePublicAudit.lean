import FanoThreefolds
import FanoThreefolds.NativeGenusSevenExistenceContractAudit

universe u

namespace FanoThreefolds.PanelE.GenusSeven.Existence

example : GenusSevenExistenceStatement.{u} := genusSevenExistenceStatement_proved.{u}

/-- The exported existence theorem expressed in the 112 coefficient coordinates,
including the invariants of the actual fibres of the seven hyperplanes. -/
theorem genusSevenExistence_public_expanded : ExpandedGenusSevenExistenceStatement.{u} :=
  genusSevenExistenceStatement_proved.{u}

#check genusSevenExistenceStatement_proved.{u}
#check genusSevenExistence_public_expanded.{u}
#print ExpandedGenusSevenExistenceStatement
#print axioms genusSevenExistenceStatement_proved
#print axioms genusSevenExistence_public_expanded

end FanoThreefolds.PanelE.GenusSeven.Existence
