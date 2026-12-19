import FanoThreefolds.NativeGenusEightRecognitionIntrinsicEquations
import FanoThreefolds.NativeGenusEightRecognitionSectionEquality

open AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

/-- Every intrinsic genus-eight index-one rank-one Fano threefold is the
scheme-theoretic linear section of the Plücker Grassmannian over its given
field. The complete anticanonical linear system induces the presentation. -/
theorem genusEightRecognitionStatement_proved : GenusEightRecognitionStatement.{u} := by
  apply recognition_of_restricted_ideal
  intro k _ _ _ X s proj sm dim v i cl hi
  letI : IsIntegral X := proj.toIsVariety.toIsIntegral
  obtain ⟨b,hb,ind,van⟩ := intrinsic_equations s dim v i hi
  exact ⟨b,hb,Slice.section_equality s dim v i hi b hb ind van⟩


end FanoThreefolds.PanelE.GenusEightRecognition
