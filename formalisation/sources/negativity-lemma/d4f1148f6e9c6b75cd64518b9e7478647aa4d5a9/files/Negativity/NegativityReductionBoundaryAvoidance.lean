import Negativity.DegreeSemanticGenericAvoidance
import Negativity.DegreeNormalCodimOneUnit
import Negativity.DegreeLocalUnitSpread

/-! A zero Cartier coefficient at a codimension-one point makes the
local equation a genuine unit at that point. Thus a curve whose generic
image is this point avoids the Cartier support in the sheaf sense. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.genericImageAvoidsSupport_of_zero_coefficient
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y : Y)
    (hy : i.base (genericPoint C) = y)
    (hycodim : coheight y = 1)
    (hcoeff : (D : AlgebraicCycle Y ℚ) y = 0) :
    P.GenericImageAvoidsSupport i := by
  have hord : Y.ord (P.equation y) y = 0 := by
    have h := P.order_eq y y (P.mem_chart y)
    have hcast : (Y.ord (P.equation y) y : ℚ) = 0 := h.symm.trans hcoeff
    exact_mod_cast hcast
  obtain ⟨v, hv⟩ := normalScheme_ord_zero_exists_stalkUnit
    Y hnormalY (P.equation y) (P.equation_ne_zero y) y hycodim hord
  change IsRegularUnitAt (P.equation (i.base (genericPoint C)))
    (i.base (genericPoint C))
  rw [hy]
  exact isRegularUnitAt_of_stalkUnit Y v hv

end Negativity
