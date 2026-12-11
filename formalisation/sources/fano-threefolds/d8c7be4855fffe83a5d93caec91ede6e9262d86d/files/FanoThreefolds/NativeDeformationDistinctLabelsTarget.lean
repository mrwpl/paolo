import FanoThreefolds.ClaudeDeformationInvariantsTarget
open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

/-- The conventional seventeen numerical keys, without an occurrence or exhaustion claim. -/
def rankOneKeys : Finset (ℤ × ℤ) :=
  {(4,1), (3,2), (2,1), (2,2), (2,3), (2,4), (2,5),
   (1,2), (1,4), (1,6), (1,8), (1,10), (1,12), (1,14), (1,16), (1,18), (1,22)}

def DistinctLabelsStatement : Prop :=

  rankOneKeys.card = 17 ∧
  (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X Z : SchemeOverField k), FanoMember X → FanoMember Z →
    ∀ (rho rho' : ℕ∞) (r d r' d' : ℤ),
    HasNumericalLabel X rho r d → HasNumericalLabel Z rho' r' d' →
    (rho, r, d) ≠ (rho', r', d') → ¬ DeformationEquivalent X Z) ∧
  (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X Z : SchemeOverField k), FanoMember X → FanoMember Z →
    ∀ a ∈ rankOneKeys, ∀ b ∈ rankOneKeys,
    HasNumericalLabel X 1 a.1 a.2 → HasNumericalLabel Z 1 b.1 b.2 →
    a ≠ b → ¬ DeformationEquivalent X Z)

def ExpandedDistinctLabelsStatement : Prop :=

  rankOneKeys.card = 17 ∧
  (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X Z : SchemeOverField k), FanoMember X → FanoMember Z →
    ∀ (rho rho' : ℕ∞) (r d r' d' : ℤ),
    HasNumericalLabel X rho r d → HasNumericalLabel Z rho' r' d' →
    (rho, r, d) ≠ (rho', r', d') → ¬ DeformationEquivalent X Z) ∧
  (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X Z : SchemeOverField k), FanoMember X → FanoMember Z →
    ∀ a ∈ rankOneKeys, ∀ b ∈ rankOneKeys,
    HasNumericalLabel X 1 a.1 a.2 → HasNumericalLabel Z 1 b.1 b.2 →
    a ≠ b → ¬ DeformationEquivalent X Z)

example : DistinctLabelsStatement.{u} = ExpandedDistinctLabelsStatement.{u} := rfl
end FanoThreefolds.PanelF.Claude20261208
