import Negativity.NegativityReductionSupportPositive

/-! The genuine support of a Cartier divisor effective on an open is
closed under specialization inside that open. Thus when a positive
horizontal strict-transform prime specializes to a point of the
exceptional fiber, that point also lies in the adjusted support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.effectiveSupport_specialization_closed_on_open
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (y z : Y) (hspec : y ⤳ z)
    (hySupp : y ∈ P.effectiveSupport)
    (hzV : z ∈ V) :
    z ∈ P.effectiveSupport := by
  have hregZ : P.equation z ∈ stalkRegularSubring Y z :=
    P.equation_mem_stalkRegularSubring_of_effective_on_open
      hnormalY V heffV z z (P.mem_chart z) hzV
  by_contra hzNotSupp
  have hunitZ : IsRegularUnitAt (P.equation z) z := by
    by_contra hzNotUnit
    exact hzNotSupp ⟨hregZ, hzNotUnit⟩
  obtain ⟨W, hzW, a, ha, heq⟩ := hunitZ
  have hyW : y ∈ W := hspec.mem_open W.isOpen hzW
  have hyChartZ : y ∈ P.chart z :=
    hspec.mem_open (P.chart z).isOpen (P.mem_chart z)
  have hunitZatY : IsRegularUnitAt (P.equation z) y := by
    refine ⟨W, hyW, a, ha, ?_⟩
    simpa using heq
  have htrans : IsRegularUnitAt
      (P.equation y / P.equation z) y :=
    P.transition y z y (P.mem_chart y) hyChartZ
  have hmul := htrans.mul hunitZatY
  have hratio : (P.equation y / P.equation z) * P.equation z =
      P.equation y := by
    field_simp [P.equation_ne_zero z]
  rw [hratio] at hmul
  exact hySupp.2 hmul

end Negativity
