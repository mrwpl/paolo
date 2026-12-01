import Negativity.DegreeSchemeHartogsUnit
import Negativity.DegreePresentationComparison

/-!
On a normal integral scheme, the local-order description of a Cartier Weil
divisor yields genuine regular-unit transitions.  This closes the first
divisor-to-line-bundle step in the projectivity interface.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem IsCartier.exists_CartierPresentation_of_normal
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {A : QWeilDivisor Y} (hA : IsCartier A) :
    Nonempty (CartierPresentation A) := by
  classical
  choose U hU g hg hord using hA
  refine ⟨{
    chart := U
    mem_chart := hU
    equation := g
    equation_ne_zero := hg
    order_eq := hord
    transition := ?_
  }⟩
  intro y y' x hx hx'
  let V : Y.Opens := U y ⊓ U y'
  apply normalScheme_regularUnitAt_of_ord_zero_on_open
    hnormal (g y / g y') (div_ne_zero (hg y) (hg y')) V x ⟨hx, hx'⟩
  intro z hz _
  rw [schemeOrd_div Y (g y) (g y') (hg y) (hg y') z]
  have heq : Y.ord (g y) z = Y.ord (g y') z := by
    exact_mod_cast (hord y z hz.1).symm.trans (hord y' z hz.2)
  omega

end Negativity
