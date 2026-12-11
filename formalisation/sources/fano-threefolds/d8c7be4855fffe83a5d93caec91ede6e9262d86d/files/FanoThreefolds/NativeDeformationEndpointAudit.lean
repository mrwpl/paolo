import FanoThreefolds.ClaudeDeformationInvariantsProof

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
#print axioms FanoThreefolds.PanelF.Claude20261208.curveComparison_of_fano_families
#print axioms FanoThreefolds.PanelF.Claude20261208.compare_affine_curve_fibres_of_extensions
#print axioms FanoThreefolds.PanelF.Claude20261208.finite_picard_extensions_of_fano
#print axioms FanoThreefolds.PanelF.Claude20261208.finite_picard_extension_of_fibre_H2
#print axioms FanoThreefolds.PanelF.Claude20261208.exists_descent_finset₁₆

end FanoThreefolds.PanelF.Claude20261208
