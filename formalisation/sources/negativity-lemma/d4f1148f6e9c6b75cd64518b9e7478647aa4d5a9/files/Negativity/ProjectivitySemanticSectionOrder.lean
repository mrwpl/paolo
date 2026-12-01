import Negativity.DegreeCartierPowers

/-!
The projectivity interface's order of a rational section of `O(nA)` is the
actual order of its regular coefficient in a Cartier chart.  This identifies
the sign of the divisor-language criterion with the associated fractional
ideal sheaf's local generator.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem sectionOrder_eq_ord_mul_localEquation
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {A : QWeilDivisor Y} (P : CartierPresentation A)
    (n : ℕ) (g : Y.functionField) (hg : g ≠ 0)
    (y z : Y) (hz : z ∈ P.chart y) :
    sectionOrder A n g z =
      (Y.ord (g * (P.equation y) ^ n) z : ℚ) := by
  rw [sectionOrder, Y.ord_mul hg (pow_ne_zero n (P.equation_ne_zero y)),
    schemeOrd_pow Y (P.equation y) (P.equation_ne_zero y) n z]
  simp [P.order_eq y z hz]

end Negativity
