import FanoThreefolds.NativeIndexOneRecognitionTarget
import FanoThreefolds.NativeGenusBoundProof
import FanoThreefolds.PanelEGenusTwoSexticRecognition
import FanoThreefolds.LowGenusThreeRecognition
import FanoThreefolds.LowGenusFourRecognition
import FanoThreefolds.LowGenusFiveRecognition
import FanoThreefolds.NativeGenusSixRecognitionProof
import FanoThreefolds.NativeGenusSevenRecognitionProof
import FanoThreefolds.NativeGenusEightRecognitionProof
import FanoThreefolds.NativeGenusNineRecognitionProof
import FanoThreefolds.NativeGenusTenRecognitionProof
import FanoThreefolds.NativeGenusTwelveRecognitionProof

universe u

namespace FanoThreefolds.PanelE.IndexOneRecognition

set_option maxHeartbeats 2400000 in
/-- Exhaustive recognition at index one. The intrinsic genus selects a
presentation of the given threefold over its original field. In genera
three and six the presentation retains both geometric alternatives. -/
theorem indexOneRecognitionStatement_proved : IndexOneRecognitionStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho index => ?_
  obtain ⟨pic, finite, cube, sections, lo, hi, ne11, genera⟩ :=
    GenusBound.genusBoundStatement_proved k X s dim ample rho index
  refine ⟨pic, finite, cube, sections, lo, hi, ne11, genera, ?_⟩
  -- The low-genus theorems use the cube of the actual anticanonical line.
  have atVolume (v : ℤ) (hv : 2 * GenusBound.anticanonicalGenus s - 2 = v) :
      LowGenus.AtVolume s dim v :=
    ⟨ample, rho, index, cube.trans hv⟩
  change Presentation s (GenusBound.anticanonicalGenus s)
  unfold Presentation
  unfold GenusBound.allowed at genera
  rcases genera with h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, genusTwoRecognitionStatement_proved k X s dim ample rho index
      (cube.trans (by norm_num [h]))⟩
  · apply Or.inr
    exact Or.inl ⟨h, LowGenus.genusThreeRecognitionStatement_proved k X s dim
      (atVolume 4 (by norm_num [h]))⟩
  · iterate 2 apply Or.inr
    exact Or.inl ⟨h, LowGenus.genusFourRecognitionStatement_proved k X s dim
      (atVolume 6 (by norm_num [h]))⟩
  · iterate 3 apply Or.inr
    exact Or.inl ⟨h, LowGenus.genusFiveRecognitionStatement_proved k X s dim
      (atVolume 8 (by norm_num [h]))⟩
  -- The higher-genus theorems take the intrinsic genus equality directly.
  · iterate 4 apply Or.inr
    exact Or.inl ⟨h, GenusSixRecognition.genusSixRecognitionStatement_proved
      k X s dim ample rho index h⟩
  · iterate 5 apply Or.inr
    exact Or.inl ⟨h, GenusSevenRecognition.genusSevenRecognitionStatement_proved
      k X s dim ample rho index h⟩
  · iterate 6 apply Or.inr
    exact Or.inl ⟨h, GenusEightRecognition.genusEightRecognitionStatement_proved
      k X s dim ample rho index h⟩
  · iterate 7 apply Or.inr
    exact Or.inl ⟨h, GenusNineRecognition.genusNineRecognitionStatement_proved
      k X s dim ample rho index h⟩
  · iterate 8 apply Or.inr
    exact Or.inl ⟨h, GenusTenRecognition.genusTenRecognitionStatement_proved
      k X s dim ample rho index h⟩
  · iterate 9 apply Or.inr
    exact ⟨h, GenusTwelveRecognition.genusTwelveRecognitionStatement_proved
      k X s dim ample rho index h⟩

end FanoThreefolds.PanelE.IndexOneRecognition
