import FanoThreefolds
import FanoThreefolds.NativeGenusNineExistenceContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence

example : GenusNineExistenceStatement.{u} := genusNineExistenceStatement_proved.{u}

/-- Check the open in the actual coefficient scheme, its original-field point, and all
the prescribed geometric fibres against the independently expanded public endpoint. -/
theorem genusNineExistence_public_expanded : ExpandedGenusNineExistenceStatement.{u} :=
  genusNineExistenceStatement_proved.{u}

#check genusNineExistenceStatement_proved.{u}
#check genusNineExistence_public_expanded.{u}
#print ExpandedGenusNineExistenceStatement
#print axioms genusNineExistenceStatement_proved
#print axioms genusNineExistence_public_expanded

end FanoThreefolds.PanelE.GenusNine.Existence
