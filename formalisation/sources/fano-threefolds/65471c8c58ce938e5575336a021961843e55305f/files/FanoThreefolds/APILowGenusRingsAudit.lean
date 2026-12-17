import FanoThreefolds.APILowGenusRingsTarget
import FanoThreefolds.APILowGenusRingsProof
universe u
namespace FanoThreefolds.PanelE.API20261207
example : LowGenusRingsStatement.{u} := lowGenusRingsStatement_proved.{u}
example : ExpandedLowGenusRings.{u} := lowGenusRingsStatement_proved.{u}
#print axioms FanoThreefolds.PanelE.API20261207.lowGenusRingsStatement_proved
end FanoThreefolds.PanelE.API20261207
