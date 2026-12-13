import FanoThreefolds
import FanoThreefolds.LowGenusTargetAudit

universe u
namespace FanoThreefolds.PanelE.LowGenus.Audit

example : GenusThreeRecognitionStatement.{u} := genusThreeRecognitionStatement_proved
example : ExpandedThree.{u} := genusThreeRecognitionStatement_proved

#print axioms FanoThreefolds.PanelE.LowGenus.genusThreeRecognitionStatement_proved

end FanoThreefolds.PanelE.LowGenus.Audit
