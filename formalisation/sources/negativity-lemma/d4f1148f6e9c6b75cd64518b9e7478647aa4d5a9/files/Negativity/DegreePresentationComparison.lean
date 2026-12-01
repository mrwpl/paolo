import Negativity.CartierPresentation

/-!
Comparison of two genuine Cartier presentations of the same Weil divisor.
The rational ratio of their local equations has zero order at every
codimension-one point of the common chart. Converting this condition to an
actual local unit on a normal variety is the separate Krull/Hartogs step.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Dividing nonzero rational functions subtracts their scheme orders. -/
theorem schemeOrd_div
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (g h : Y.functionField) (hg : g ≠ 0) (hh : h ≠ 0)
    (x : Y) :
    Y.ord (g / h) x = Y.ord g x - Y.ord h x := by
  have hmul := Y.ord_mul (div_ne_zero hg hh) hh (x := x)
  rw [div_mul_cancel₀ g hh] at hmul
  omega

/-- The quotient of local equations for two presentations of the same
Weil divisor has no codimension-one zeros or poles wherever both charts
apply. This is a genuine consequence of equality of their Weil cycles;
it does not yet claim that the quotient is a regular unit. -/
theorem CartierPresentation.ratio_ord_eq_zero
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P Q : CartierPresentation D)
    (y y' x : Y) (hx : x ∈ P.chart y) (hx' : x ∈ Q.chart y') :
    Y.ord (P.equation y / Q.equation y') x = 0 := by
  rw [schemeOrd_div Y _ _ (P.equation_ne_zero y)
    (Q.equation_ne_zero y') x]
  have hP := P.order_eq y x hx
  have hQ := Q.order_eq y' x hx'
  have heq : Y.ord (P.equation y) x = Y.ord (Q.equation y') x := by
    exact_mod_cast hP.symm.trans hQ
  omega

end Negativity
