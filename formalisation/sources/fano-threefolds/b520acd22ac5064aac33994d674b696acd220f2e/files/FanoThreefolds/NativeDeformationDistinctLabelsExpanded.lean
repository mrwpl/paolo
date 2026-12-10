import FanoThreefolds.NativeDeformationDistinctLabelsProof

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelF.API20261208
universe u

namespace FanoThreefolds.PanelF.Claude20261208

example : DistinctLabelsStatement.{u} := distinctLabelsStatement_proved.{u}

example :
    rankOneKeys.card = 17 ∧
    (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
        (X Z : SchemeOverField k), FanoMember X → FanoMember Z →
      ∀ (ρ σ : ℕ∞) (i d j e : ℤ),
        (HasPicardNumber X ρ ∧
          IsGreatest {n : ℤ | 0 < n ∧ AnticanonicalDivisible X n} i ∧
          HasAnticanonicalVolume X (i ^ 3 * d)) →
        (HasPicardNumber Z σ ∧
          IsGreatest {n : ℤ | 0 < n ∧ AnticanonicalDivisible Z n} j ∧
          HasAnticanonicalVolume Z (j ^ 3 * e)) →
        (ρ, i, d) ≠ (σ, j, e) → ¬ DeformationEquivalent X Z) ∧
    (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
        (X Z : SchemeOverField k), FanoMember X → FanoMember Z →
      ∀ a ∈ rankOneKeys, ∀ b ∈ rankOneKeys,
        (HasPicardNumber X 1 ∧ HasExactIndex X a.1 ∧ HasAnticanonicalVolume X (a.1 ^ 3 * a.2)) →
        (HasPicardNumber Z 1 ∧ HasExactIndex Z b.1 ∧ HasAnticanonicalVolume Z (b.1 ^ 3 * b.2)) →
        a ≠ b → ¬ DeformationEquivalent X Z) :=
  distinctLabelsStatement_proved.{u}

#print axioms FanoThreefolds.PanelF.Claude20261208.distinctLabelsStatement_proved
#print axioms FanoThreefolds.PanelF.Claude20261208.rankOneKeys_card
#print axioms FanoThreefolds.PanelF.Claude20261208.hasExactIndex_ne_zero
#print axioms FanoThreefolds.PanelF.Claude20261208.hasNumericalLabel_unique
#print axioms FanoThreefolds.PanelF.Claude20261208.not_deformationEquivalent_of_distinctLabels
end FanoThreefolds.PanelF.Claude20261208
