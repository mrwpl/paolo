import FanoThreefolds

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelF.API20261208

universe u

namespace FanoThreefolds.PanelF.Claude20261208

example : DeformationInvariantsStatement.{u} := deformationInvariantsStatement_proved.{u}

-- The two final coordinates are the greatest positive divisor and its
-- cubic multiple in the intrinsic anticanonical volume.
example :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
        (X Z : SchemeOverField k), FanoMember X → DeformationEquivalent X Z →
      FanoMember Z ∧
        (∀ ρ : ℕ∞, HasPicardNumber X ρ ↔ HasPicardNumber Z ρ) ∧
        (∀ n : ℤ, AnticanonicalDivisible X n ↔ AnticanonicalDivisible Z n) ∧
        (∀ r : ℤ, IsGreatest {n : ℤ | 0 < n ∧ AnticanonicalDivisible X n} r ↔
          IsGreatest {n : ℤ | 0 < n ∧ AnticanonicalDivisible Z n} r) ∧
        (∀ v : ℤ, HasAnticanonicalVolume X v ↔ HasAnticanonicalVolume Z v) ∧
        (∀ (ρ : ℕ∞) (r d : ℤ),
          (HasPicardNumber X ρ ∧ HasExactIndex X r ∧ HasAnticanonicalVolume X (r ^ 3 * d)) ↔
          (HasPicardNumber Z ρ ∧ HasExactIndex Z r ∧ HasAnticanonicalVolume Z (r ^ 3 * d))) :=
  deformationInvariantsStatement_proved.{u}

#print axioms FanoThreefolds.PanelF.Claude20261208.deformationInvariantsStatement_proved

end FanoThreefolds.PanelF.Claude20261208
