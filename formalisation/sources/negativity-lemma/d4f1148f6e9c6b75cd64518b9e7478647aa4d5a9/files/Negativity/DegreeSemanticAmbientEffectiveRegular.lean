import Negativity.ProjectivitySemanticSchemeHartogs
import Negativity.CartierPresentation

/-! On a normal variety, every local equation of an effective Cartier
divisor is genuinely regular in all stalks of its chart. This is the
ambient regularity prerequisite for pulling its canonical section to a
curve whose generic point avoids the divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.equation_mem_stalkRegularSubring_of_effective
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hD : Effective D)
    (y z : Y) (hz : z ∈ P.chart y) :
    P.equation y ∈ stalkRegularSubring Y z := by
  apply normalScheme_mem_stalkRegularSubring_of_ord_nonneg_on_open
    hnormalY _ (P.equation_ne_zero y) (P.chart y) z hz
  intro w hw _
  have hord := P.order_eq y w hw
  have hnonneg := hD w
  rw [hord] at hnonneg
  exact_mod_cast hnonneg

end Negativity
