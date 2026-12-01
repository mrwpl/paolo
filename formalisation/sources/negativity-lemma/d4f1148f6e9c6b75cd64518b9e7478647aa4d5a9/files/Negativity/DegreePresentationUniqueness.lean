import Negativity.DegreeSchemeHartogsUnit
import Negativity.DegreePresentationComparison

/-! Cartier-to-Weil injectivity on normal varieties: local equations of
two honest Cartier presentations of the same Weil divisor differ by a
genuine regular unit on their common chart. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.cross_transition_of_normal
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {D : QWeilDivisor Y} (P Q : CartierPresentation D)
    (y y' x : Y) (hx : x ∈ P.chart y) (hx' : x ∈ Q.chart y') :
    IsRegularUnitAt (P.equation y / Q.equation y') x := by
  let V : Y.Opens := P.chart y ⊓ Q.chart y'
  have hxV : x ∈ V := ⟨hx, hx'⟩
  have hneq : P.equation y / Q.equation y' ≠ 0 :=
    div_ne_zero (P.equation_ne_zero y) (Q.equation_ne_zero y')
  apply normalScheme_regularUnitAt_of_ord_zero_on_open
    hnormal _ hneq V x hxV
  intro z hzV _
  exact P.ratio_ord_eq_zero Q y y' z hzV.1 hzV.2

end Negativity
