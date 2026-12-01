import Negativity.DegreeOrderPowers
import Negativity.CartierPresentation

/-! Positive multiples of an honest Cartier presentation remain honest
Cartier presentations. The local equations and transition units are raised
to the same power. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem IsRegularUnitAt.pow
    {Y : Scheme.{u}} [IsIntegral Y]
    {h : Y.functionField} {x : Y}
    (hh : IsRegularUnitAt h x) (n : ℕ) :
    IsRegularUnitAt (h ^ n) x := by
  obtain ⟨U, hx, a, ha, heq⟩ := hh
  refine ⟨U, hx, a ^ n, ha.pow n, ?_⟩
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [map_pow, heq]

/-- The underlying Weil divisor and its actual Cartier cocycle scale
together under a natural multiple. -/
def CartierPresentation.nsmul
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (n : ℕ) :
    CartierPresentation (n • D) where
  chart := P.chart
  mem_chart := P.mem_chart
  equation := fun y => (P.equation y) ^ n
  equation_ne_zero := fun y => pow_ne_zero n (P.equation_ne_zero y)
  order_eq := by
    intro y z hz
    rw [schemeOrd_pow Y (P.equation y) (P.equation_ne_zero y) n z]
    simp [P.order_eq y z hz, nsmul_eq_mul]
  transition := by
    intro y y' x hx hx'
    rw [← div_pow]
    exact (P.transition y y' x hx hx').pow n

end Negativity
