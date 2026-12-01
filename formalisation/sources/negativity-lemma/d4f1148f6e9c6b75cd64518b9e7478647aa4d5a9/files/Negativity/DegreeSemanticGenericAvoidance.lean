import Negativity.DegreeSemanticGenericRegularPullback
import Negativity.DegreeRegularUnitMul

/-! If the generic image of an integral curve avoids the support of an
effective Cartier divisor, the local equation at that image is a unit.
The Cartier transition laws propagate the unit condition to every chart
whose preimage meets the curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The local Cartier equation is invertible at the image of the curve's
generic point. For an effective Cartier divisor this is precisely the
condition that the generic image lies outside its support. -/
def CartierPresentation.GenericImageAvoidsSupport
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) : Prop :=
  IsRegularUnitAt (P.equation (i.base (genericPoint C)))
    (i.base (genericPoint C))

theorem CartierPresentation.equation_isRegularUnitAt_generic_of_avoids
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (havoid : P.GenericImageAvoidsSupport i)
    (y : Y) (hy : i.base (genericPoint C) ∈ P.chart y) :
    IsRegularUnitAt (P.equation y) (i.base (genericPoint C)) := by
  let y₀ := i.base (genericPoint C)
  have htrans : IsRegularUnitAt (P.equation y / P.equation y₀) y₀ :=
    P.transition y y₀ y₀ hy (P.mem_chart y₀)
  have hmul := htrans.mul havoid
  have hratio : (P.equation y / P.equation y₀) * P.equation y₀ =
      P.equation y := by
    field_simp [P.equation_ne_zero y₀]
  rw [hratio] at hmul
  exact hmul

end Negativity
