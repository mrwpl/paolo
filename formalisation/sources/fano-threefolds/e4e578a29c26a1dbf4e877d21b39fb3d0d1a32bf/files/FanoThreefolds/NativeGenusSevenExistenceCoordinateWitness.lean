import FanoThreefolds.NativeGenusSevenExistenceCoordinateRows
import FanoThreefolds.NativeGenusSevenExistenceSevenMeet

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence

/-- Seven independent regular rows on the spinor charts over the original
field, whose actual projective section is nonempty. -/
theorem exists_regular_seven_from_coordinates (k : Type u) [Field k] [CharZero k] :
    ∃ L : Fin 7 → Form k, LinearIndependent k L ∧ Flag.regularRows L ∧
      Nonempty (sectionIdeal L).subscheme := by
  obtain ⟨L,lin,reg⟩ := exists_regular_independent_spinor_rows k
  exact ⟨L,lin,reg,all_spinor_seven_nonempty k L⟩

end FanoThreefolds.PanelE.GenusSeven.Existence
