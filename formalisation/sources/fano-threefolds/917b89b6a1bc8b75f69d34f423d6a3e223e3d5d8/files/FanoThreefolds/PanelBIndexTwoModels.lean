import FanoThreefolds.PanelBMarkedPencilBound
import FanoThreefolds.PanelBClassificationAssembly
import FanoThreefolds.PanelBIntrinsicGrassmannianSection

universe u
namespace FanoThreefolds.PanelB.DegreeBound

/-- The five polarized models over the original field exhaust the numerical
Picard-rank-one, exact-index-two smooth projective Fano threefolds. -/
theorem rankOneIndexTwoModelStatement_proved : RankOneIndexTwoModelStatement.{u} :=
  rankOneIndexTwoModel_of_bound_and_degreeFive
    primitiveIndexTwoDegreeBoundStatement_proved primitiveDegreeFiveRecognitionStatement_proved

end FanoThreefolds.PanelB.DegreeBound
