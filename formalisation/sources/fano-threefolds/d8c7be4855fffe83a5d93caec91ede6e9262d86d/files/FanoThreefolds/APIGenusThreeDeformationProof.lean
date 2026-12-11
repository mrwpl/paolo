import FanoThreefolds.APIGenusThreeDeformationUnit01
import FanoThreefolds.APIGenusThreeDeformationUnit05
import FanoThreefolds.APIGenusThreeDeformationUnit06
import FanoThreefolds.APIGenusThreeDeformationUnit07
import FanoThreefolds.APIGenusThreeDeformationUnit08
import FanoThreefolds.LowGenusThreeRecognition

universe u
namespace FanoThreefolds.PanelE.API20261208
theorem genusThreeDeformationStatement_proved : GenusThreeDeformationStatement.{u} := by
  intro k _ _ _ X s _ _ dim volume
  obtain ⟨j, _, complete, embedded | cover⟩ :=
    LowGenus.genusThreeRecognitionStatement_proved k X s dim volume
  · obtain ⟨closed,F,nz,ker⟩ := embedded
    exact quartic_constant_family s ⟨j,F,closed,nz,ker,complete.1⟩
  · obtain ⟨Q,G,nq,quartic_ne_zero,m,special⟩ := doubleQuadric_pencil_at_zero s dim volume j complete cover
    let W := coverPair Q G
    letI : AlgebraicGeometry.IsProper W.pencil.toSpec := W.pencil.proper
    letI : AlgebraicGeometry.Flat W.pencil.toSpec := cover_pencil_flat Q G quartic_ne_zero
    apply family_of_flat_pencil s W.pencil.toSpec m special
    · intro Z e
      rw [← complete.1]
      exact genusThree_of_double_iso j cover e
    · intro a ha
      obtain ⟨w,sq⟩ := W.pencil_fibre a
      exact ⟨_,_,w,sq,quartic_of_move Q G a ha (quartic_ne_zero a)⟩
end FanoThreefolds.PanelE.API20261208
