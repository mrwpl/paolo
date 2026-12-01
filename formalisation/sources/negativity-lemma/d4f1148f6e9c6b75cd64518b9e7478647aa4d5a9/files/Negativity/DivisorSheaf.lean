import Negativity.LineBundle

/-!
Rational sections of the fractional ideal sheaf associated to a Weil divisor.
For a Cartier divisor this should form an invertible module sheaf. The zero
function is included separately because Mathlib's `Scheme.ord 0` has a junk
value of zero rather than positive infinity.
-/

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Nonzero rational functions whose divisor plus `D` is effective on `U`,
together with the zero section. -/
def rationalSections {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (D : QWeilDivisor Y) (U : Y.Opens) : Set Y.functionField :=
  {0} ∪ {g | g ≠ 0 ∧ ∀ z : Y, z ∈ U →
    0 ≤ (Y.ord g z : ℚ) + (D : AlgebraicCycle Y ℚ) z}

end Negativity
