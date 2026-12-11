import FanoThreefolds

universe u
open FanoThreefolds.PanelE.API20261207
example : LowGenusRingsStatement.{u} := lowGenusRingsStatement_proved
example : ExpandedLowGenusRings.{u} := lowGenusRingsStatement_proved
#print axioms FanoThreefolds.PanelE.API20261207.lowGenusRingsStatement_proved
