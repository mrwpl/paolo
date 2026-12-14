import FanoThreefolds.NativeGenusSevenExistenceGeometricAudit
import FanoThreefolds.NativeGenusSevenExistenceContractAudit
import FanoThreefolds.NativeGenusSevenExistenceProof

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence

example : GenusSevenExistenceStatement.{u} := genusSevenExistenceStatement_proved.{u}

theorem genusSevenExistence_expanded_proved : ExpandedGenusSevenExistenceStatement.{u} :=
  genusSevenExistenceStatement_proved.{u}

#check genusSevenExistenceStatement_proved.{u}
#check genusSevenExistence_expanded_proved.{u}
#print axioms genusSevenExistenceStatement_proved
#print axioms genusSevenExistence_expanded_proved

end FanoThreefolds.PanelE.GenusSeven.Existence
