import Negativity.NegativityReductionBoundaryAvoidance
import Negativity.DegreeRegularUnitMul

/-! A zero Cartier coefficient at a normal codimension-one point yields
an actual open neighborhood on which every local Cartier equation is a
regular unit at its own point. This is the open locus in which the generic
point of a surface-cut curve must be chosen in higher dimensions. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.exists_open_unit_locus_of_zero_coefficient
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y : Y) (hycodim : coheight y = 1)
    (hcoeff : (D : AlgebraicCycle Y ℚ) y = 0) :
    ∃ V : Y.Opens, y ∈ V ∧
      ∀ z : Y, z ∈ V → IsRegularUnitAt (P.equation z) z := by
  have hord : Y.ord (P.equation y) y = 0 := by
    have h := P.order_eq y y (P.mem_chart y)
    have hcast : (Y.ord (P.equation y) y : ℚ) = 0 := h.symm.trans hcoeff
    exact_mod_cast hcast
  obtain ⟨v, hv⟩ := normalScheme_ord_zero_exists_stalkUnit
    Y hnormalY (P.equation y) (P.equation_ne_zero y) y hycodim hord
  obtain ⟨U, hyU, a, ha, heq⟩ :=
    isRegularUnitAt_of_stalkUnit Y v hv
  let V : Y.Opens := U ⊓ P.chart y
  refine ⟨V, ⟨hyU, P.mem_chart y⟩, ?_⟩
  intro z hzV
  have hunitY : IsRegularUnitAt (P.equation y) z := by
    refine ⟨U, hzV.1, a, ha, ?_⟩
    simpa using heq
  have htrans : IsRegularUnitAt
      (P.equation z / P.equation y) z :=
    P.transition z y z (P.mem_chart z) hzV.2
  have hmul := htrans.mul hunitY
  have hratio : (P.equation z / P.equation y) * P.equation y =
      P.equation z := by
    field_simp [P.equation_ne_zero y]
  rw [hratio] at hmul
  exact hmul

theorem CartierPresentation.genericImageAvoidsSupport_of_mem_unit_locus
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (V : Y.Opens)
    (hunitV : ∀ z : Y, z ∈ V → IsRegularUnitAt (P.equation z) z)
    (hgeneric : i.base (genericPoint C) ∈ V) :
    P.GenericImageAvoidsSupport i := by
  exact hunitV _ hgeneric

end Negativity
