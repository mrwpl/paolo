import Negativity.DegreeSemanticGenericAvoidance
import Negativity.ProjectivitySemanticNonvanishing

/-! The generic-support condition used for effective Cartier restriction
is the nonvanishing condition of the actual canonical section of O(D).
This rules out an opaque or artificially strengthened avoidance predicate. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.genericImageAvoidsSupport_iff_canonicalSection_nonvanishing
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (i : C ⟶ Y) :
    P.GenericImageAvoidsSupport i ↔
      IsNonvanishingAt (𝟙 Y) D 1 (1 : Y.functionField) ⊤
        (i.base (genericPoint C)) := by
  let y := i.base (genericPoint C)
  have h := P.isNonvanishingAt_iff_local_coefficient_unit
    hnormalY (𝟙 Y) 1 (1 : Y.functionField) one_ne_zero ⊤ y (by simp)
  simpa [CartierPresentation.GenericImageAvoidsSupport] using h.symm

end Negativity
