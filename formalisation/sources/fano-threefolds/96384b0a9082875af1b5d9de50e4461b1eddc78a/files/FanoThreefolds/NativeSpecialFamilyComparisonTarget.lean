import FanoThreefolds.NativeSpecialFamilyComparisonModel

open AlgebraicGeometry
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison

/-- A single deformation class within each set of supplied presentations. -/
def SpecialFamilyComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    (∀ X Z : SchemeOverField k, SuppliedThree X → SuppliedThree Z → DeformationEquivalent X Z) ∧
    (∀ X Z : SchemeOverField k, SuppliedSix X → SuppliedSix Z → DeformationEquivalent X Z)

end FanoThreefolds.PanelF.SpecialFamilyComparison
