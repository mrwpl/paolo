import Negativity.NegativityReductionSupportCrossing
import Negativity.NegativityReductionLocalEffective

/-! A positive prime coefficient of an effective Cartier divisor lies in
the genuine local-equation support. This identifies the positive strict
transform of a base zero as a point of the support used by the crossing
criterion. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.mem_effectiveSupport_of_positive_coefficient_on_open
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (z : Y) (hzV : z ∈ V)
    (hpos : 0 < ((D : AlgebraicCycle Y ℚ) z)) :
    z ∈ P.effectiveSupport := by
  constructor
  · exact P.equation_mem_stalkRegularSubring_of_effective_on_open
      hnormalY V heffV z z (P.mem_chart z) hzV
  · intro hunit
    have hord : Y.ord (P.equation z) z = 0 := hunit.ord_eq_zero
    have hcoeff := P.order_eq z z (P.mem_chart z)
    rw [hord] at hcoeff
    simp at hcoeff
    exact (ne_of_gt hpos) hcoeff

end Negativity
