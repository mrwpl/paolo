import FanoThreefolds.LowGenusFourDoubleExclusion
import FanoThreefolds.LowGenusFourEmbeddedIdeal

open AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelE.LowGenus

/-- The complete anticanonical linear system of every original-field
primitive genus-four Fano threefold embeds it as the full (2,3) intersection. -/
theorem genusFourRecognitionStatement_proved : GenusFourRecognitionStatement.{u} := by
  intro k _ _ _ X s _ _ dim v
  obtain ⟨j,_,comp,closed | double⟩ := fixedAmbientMap s dim 5 v (by decide)
  · letI : IsClosedImmersion j := closed
    exact ⟨j,closed,comp,genusFour_ideal_of_complete_embedding s dim v j comp⟩
  · exact (genusFour_not_doubleMap s dim v j comp double).elim

end FanoThreefolds.PanelE.LowGenus
