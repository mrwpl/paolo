import FanoThreefolds.NativeGenusNineExistenceContractAudit
import FanoThreefolds.NativeGenusNineExistenceGeometricAudit
import FanoThreefolds.NativeGenusNineExistenceProof

universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence

example : GenusNineExistenceStatement.{u} := genusNineExistenceStatement_proved.{u}
theorem genusNineExistence_expanded_proved : ExpandedGenusNineExistenceStatement.{u} :=
  genusNineExistenceStatement_proved.{u}

#check genusNineExistenceStatement_proved.{u}
#check genusNineExistence_expanded_proved.{u}
#print axioms coefficientOpen_geometry
#print axioms genusNineExistenceStatement_proved
#print axioms genusNineExistence_expanded_proved

end FanoThreefolds.PanelE.GenusNine.Existence
