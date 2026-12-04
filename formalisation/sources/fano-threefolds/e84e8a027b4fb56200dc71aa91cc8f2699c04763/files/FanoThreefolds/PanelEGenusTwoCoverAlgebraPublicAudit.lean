import FanoThreefolds

universe u
namespace FanoThreefolds.PanelE
example : GenusTwoCoverAlgebraStatement.{u} := genusTwoCoverAlgebraStatement_proved.{u}
example : ExpandedGenusTwoCoverAlgebraStatement.{u} := genusTwoCoverAlgebraStatement_proved.{u}
example : GenusTwoCoverAlgebraForMapStatement.{u} := genusTwoCoverAlgebraStatement_proved.{u}.1
example : GenusTwoIntrinsicCoverAlgebraStatement.{u} := genusTwoCoverAlgebraStatement_proved.{u}.2
#check genusTwoCoverAlgebraStatement_proved.{u}
end FanoThreefolds.PanelE
#print axioms FanoThreefolds.PanelE.GenusTwoCoverAlgebraData
#print axioms FanoThreefolds.PanelE.GenusTwoCoverAlgebraForMapStatement
#print axioms FanoThreefolds.PanelE.GenusTwoIntrinsicCoverAlgebraStatement
#print axioms FanoThreefolds.PanelE.GenusTwoCoverAlgebraStatement
#print axioms FanoThreefolds.PanelE.ExpandedGenusTwoCoverAlgebraStatement
#print axioms FanoThreefolds.PanelE.genusTwoKernelIsoNegThree
#print axioms FanoThreefolds.PanelE.genusTwoCoverAlgebraForMap
#print axioms FanoThreefolds.PanelE.genusTwoCoverAlgebraStatement_proved
