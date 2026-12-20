import FanoThreefolds.NativeSpecialFamilyComparisonTarget
import FanoThreefolds.NativeSpecialFamilyComparisonQuartics
import FanoThreefolds.NativeSpecialFamilyComparisonSix

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison

/-- The two genus-three presentations and the two genus-six presentations
each give a single deformation class among the supplied models. -/
theorem specialFamilyComparisonStatement_proved : SpecialFamilyComparisonStatement.{u} := by
  intro k _ _ _
  exact ⟨compare_three,GM.compare_six⟩

end FanoThreefolds.PanelF.SpecialFamilyComparison
