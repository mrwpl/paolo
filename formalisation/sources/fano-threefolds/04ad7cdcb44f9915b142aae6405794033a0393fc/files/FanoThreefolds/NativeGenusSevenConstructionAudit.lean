import FanoThreefolds.NativeGenusSevenConstructionProof
import FanoThreefolds.NativeGenusSevenConstructionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusSeven

example : GenusSevenConstructionStatement.{u} := genusSevenConstructionStatement_proved.{u}
example : ExpandedGenusSevenConstructionStatement.{u} := genusSevenConstructionStatement_proved.{u}

#check Orthogonal.spinorIdeal_identifies_positive_orthogonal_grassmannian.{u}
#print axioms Orthogonal.spinorIdeal_identifies_positive_orthogonal_grassmannian
#print axioms genusSevenConstructionStatement_proved

end FanoThreefolds.PanelE.GenusSeven
