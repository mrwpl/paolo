import Negativity.DegreePullbackUnitGroup
import Negativity.DegreeOrderPowers

/-! Negation of an honest Cartier presentation retains genuine regular-unit
transitions and reverses the represented Weil divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem schemeOrd_inv
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (h : Y.functionField) (hh : h ≠ 0) (x : Y) :
    Y.ord h⁻¹ x = -Y.ord h x := by
  have hmul := Y.ord_mul hh (inv_ne_zero hh) (x := x)
  rw [mul_inv_cancel₀ hh, schemeOrd_one] at hmul
  omega

/-- Inverting each local equation produces an honest presentation of the
negative divisor, with reciprocal regular-unit transitions. -/
def CartierPresentation.neg
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    CartierPresentation (-D) where
  chart := P.chart
  mem_chart := P.mem_chart
  equation := fun y => (P.equation y)⁻¹
  equation_ne_zero := fun y => inv_ne_zero (P.equation_ne_zero y)
  order_eq := by
    intro y z hz
    rw [schemeOrd_inv Y (P.equation y) (P.equation_ne_zero y) z]
    simp [P.order_eq y z hz]
  transition := by
    intro y y' x hx hx'
    convert (P.transition y y' x hx hx').inv using 1
    field_simp [P.equation_ne_zero y, P.equation_ne_zero y']

/-- Q-Cartierness is closed under negation, using the same positive index. -/
theorem IsQCartier.neg
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (hD : IsQCartier D) : IsQCartier (-D) := by
  obtain ⟨n, hn, ⟨P⟩⟩ := hD
  refine ⟨n, hn, ?_⟩
  simpa only [smul_neg] using
    (⟨P.neg⟩ : Nonempty (CartierPresentation (-(n • D))))

end Negativity
