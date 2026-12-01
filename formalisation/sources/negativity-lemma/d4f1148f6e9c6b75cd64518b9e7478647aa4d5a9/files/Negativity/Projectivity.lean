import Negativity.TargetInterface
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
An expression-level projectivity interface for integral locally Noetherian schemes.
It uses the standard equivalence on a quasi-compact quasi-separated base:
projective iff proper and relatively ample invertible sheaf. On an integral
scheme, a line bundle has a rational trivialization, represented here by an
integral Cartier divisor. The equivalence with projective-bundle embeddings
remains a semantic verification obligation; this file does not prove it.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A Weil divisor is Cartier when it is locally the divisor of a nonzero
rational function. On a normal integral scheme this is the usual Cartier
criterion, rather than an arbitrary predicate. -/
def IsCartier {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (A : QWeilDivisor Y) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    ∃ g : Y.functionField, g ≠ 0 ∧
      ∀ z : Y, z ∈ U → (A : AlgebraicCycle Y ℚ) z = (Y.ord g z : ℚ)

/-- The order of the zero divisor of the rational section `g` of `O(nA)`. -/
def sectionOrder {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (A : QWeilDivisor Y) (n : ℕ) (g : Y.functionField) (z : Y) : ℚ :=
  (Y.ord g z : ℚ) + (n : ℚ) * (A : AlgebraicCycle Y ℚ) z

/-- A rational section of `O(nA)` is nonvanishing at `y` if its zero divisor
vanishes on a neighborhood of `y` inside the chosen base open. -/
def IsNonvanishingAt {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (A : QWeilDivisor Y) (n : ℕ) (g : Y.functionField)
    (V : X.Opens) (y : Y) : Prop :=
  ∃ U : Y.Opens, y ∈ U ∧ U ≤ f ⁻¹ᵁ V ∧
    ∀ z : Y, z ∈ U → sectionOrder A n g z = 0

/-- The Cartier divisor `A` is relatively ample: over every affine base open,
positive tensor powers have regular rational sections whose affine nonvanishing
loci cover the inverse image. This is the affine-section criterion for relative
ampleness, stated in divisor language. -/
def IsRelativelyAmpleCartier {Y X : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (A : QWeilDivisor Y) : Prop :=
  ∀ V : X.Opens, IsAffineOpen V → ∀ y : Y, f.base y ∈ V →
    ∃ n : ℕ, 0 < n ∧ ∃ g : Y.functionField, g ≠ 0 ∧
      (∀ z : Y, f.base z ∈ V → 0 ≤ sectionOrder A n g z) ∧
      ∃ W : Y.Opens, IsAffineOpen W ∧ y ∈ W ∧
        ∀ z : Y, z ∈ W ↔ IsNonvanishingAt f A n g V z

/-- Projectivity via properness and a relatively ample Cartier divisor on the
source. For the normal finite-type bases in the target, this is equivalent to
the standard closed-immersion-into-a-projective-bundle definition, pending a
formal semantic bridge. -/
class IsProjectiveMorphism {Y X : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y] (f : Y ⟶ X) : Prop
    extends IsProper f where
  exists_ample_cartier : ∃ A : QWeilDivisor Y,
    IsCartier A ∧ IsRelativelyAmpleCartier f A

end Negativity
