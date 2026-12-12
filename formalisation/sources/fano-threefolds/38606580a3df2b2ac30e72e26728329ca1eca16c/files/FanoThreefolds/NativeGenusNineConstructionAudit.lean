import FanoThreefolds.NativeGenusNineConstructionProof
import FanoThreefolds.NativeGenusNineConstructionContractAudit

universe u
namespace FanoThreefolds.PanelE.GenusNine

example : GenusNineConstructionStatement.{u} := genusNineConstructionStatement_proved.{u}
example : ExpandedGenusNineConstructionStatement.{u} := genusNineConstructionStatement_proved.{u}
#print axioms genusNineConstructionStatement_proved

end FanoThreefolds.PanelE.GenusNine
