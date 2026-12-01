import Negativity.DegreeSemanticGenericSupport
import Negativity.DegreeSemanticAmbientEffectiveRegular
import Negativity.DegreeSemanticGenericRegularPullback
import Negativity.DegreeCechOrder

/-! The canonical section of an effective Cartier divisor, pulled to a
curve that is generically outside its support, has nonnegative local
order. The curve map need not be dominant. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.effective_localEquation_pulledOrder_nonneg
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hD : Effective D)
    (i : C ⟶ Y) (havoid : P.GenericImageAvoidsSupport i)
    (c : C) (hc : coheight c = 1) :
    0 ≤ C.ord
      (pullbackRegularUnitAt i (genericPoint C) (P.equation (i.base c))
        (P.equation_isRegularUnitAt_generic_of_avoids i havoid
          (i.base c) (P.generic_mem_chart_of_mem i c (i.base c)
            (P.mem_chart (i.base c))))) c := by
  let y := i.base c
  have hreg : P.equation y ∈ stalkRegularSubring Y y :=
    P.equation_mem_stalkRegularSubring_of_effective hnormalY hD y y
      (P.mem_chart y)
  exact pullbackRegularUnitAt_generic_order_nonneg i c hc
    (P.equation y) hreg _

end Negativity
