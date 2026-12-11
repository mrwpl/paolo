import FanoThreefolds.ClaudeGenusEightExistenceUnit12

/-! The genus-eight existence box. The open set is the complement of the proper image of the
non-smooth part of the universal family of five-hyperplane Plücker cuts, intersected with the
image of its relative-dimension-three smooth locus and the independence locus; its rational
point comes from three generic shortenings of the accepted eight-form test slice. -/

universe u
namespace FanoThreefolds.PanelE.Claude20261209.GenusEight

theorem genusEightExistenceStatement_proved : GenusEightExistenceStatement.{u} :=
  statement_of_witness (fun k _ _ _ => witness k)

end FanoThreefolds.PanelE.Claude20261209.GenusEight
