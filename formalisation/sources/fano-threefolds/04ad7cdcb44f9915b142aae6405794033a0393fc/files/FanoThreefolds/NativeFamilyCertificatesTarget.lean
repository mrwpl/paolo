import FanoThreefolds.NativeFamilyCertificatesModel

open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208

universe u
namespace FanoThreefolds.PanelF.FamilyCertificates

/-- Each conventional key has a member and forms one geometric deformation
class. Every intrinsic input has a key unique even among all integer pairs.
The last comparison applies to two inputs before either key is chosen.
It includes both presentations at (1,4), both at (1,10), and all admissible
genus-twelve nets at (1,22). -/
def FamilyCertificatesStatement : Prop :=
  rankOneKeys.card = 17 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    (∀ a ∈ rankOneKeys, SingleClass k a) ∧
    (∀ X : SchemeOverField k, Intrinsic X →
      ∃ a ∈ rankOneKeys, HasNumericalLabel X 1 a.1 a.2 ∧
        ∀ b : ℤ × ℤ, HasNumericalLabel X 1 b.1 b.2 → b = a) ∧
    ∀ X Z : SchemeOverField k, Intrinsic X → Intrinsic Z →
      (DeformationEquivalent X Z ↔
        ∃ a ∈ rankOneKeys, HasNumericalLabel X 1 a.1 a.2 ∧ HasNumericalLabel Z 1 a.1 a.2)

end FanoThreefolds.PanelF.FamilyCertificates
