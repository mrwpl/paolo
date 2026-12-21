import FanoThreefolds.PanelEGenusTwoCoverAlgebraTrace

open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds.PanelE

theorem genusTwoCoverAlgebraStatement_proved : GenusTwoCoverAlgebraStatement.{u} := by
  refine ⟨genusTwoCoverAlgebraForMap, ?_⟩
  refine fun k _ _ _ X s _ _ dim ample rho index volume => ?_
  obtain ⟨four, generates, π, tri, pol, bij, finite, flat, rank⟩ :=
    genusTwoCompleteMap_of_volume_two s dim ample rho index volume
  letI : IsFinite π := finite
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := rank
  letI : Surjective π := Stacks.Morphisms.surjective_of_isFiniteLocallyFreeOfRank π 2 (by decide)
  exact ⟨four, generates, π, tri, pol, bij, finite, inferInstance, flat, rank,
    genusTwoCoverAlgebraForMap k X s dim ample volume π tri pol rank⟩

end FanoThreefolds.PanelE
