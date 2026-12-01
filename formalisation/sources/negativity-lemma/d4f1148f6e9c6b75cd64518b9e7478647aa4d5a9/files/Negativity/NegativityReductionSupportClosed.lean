import Negativity.NegativityReductionSupportSpecialization

/-! On an open where a Cartier divisor is effective, the complement of
its genuine local-equation support is open. This gives the topological
closed-support fact needed for closure of a positive strict transform to
carry support to the exceptional fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set

namespace Negativity

universe u

theorem CartierPresentation.isOpen_effectiveSupport_complement_on_open
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w)) :
    IsOpen (V.carrier \ P.effectiveSupport) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  have hzV : z ∈ V := hz.1
  have hregZ : P.equation z ∈ stalkRegularSubring Y z :=
    P.equation_mem_stalkRegularSubring_of_effective_on_open
      hnormalY V heffV z z (P.mem_chart z) hzV
  have hunitZ : IsRegularUnitAt (P.equation z) z := by
    by_contra hnotunit
    exact hz.2 ⟨hregZ, hnotunit⟩
  obtain ⟨W, hzW, a, ha, heq⟩ := hunitZ
  let T : Y.Opens := (W ⊓ P.chart z) ⊓ V
  refine ⟨T.carrier, ?_, T.isOpen, ⟨⟨hzW, P.mem_chart z⟩, hzV⟩⟩
  intro w hw
  have hwW : w ∈ W := hw.1.1
  have hwChart : w ∈ P.chart z := hw.1.2
  have hwV : w ∈ V := hw.2
  have hunitZatW : IsRegularUnitAt (P.equation z) w := by
    refine ⟨W, hwW, a, ha, ?_⟩
    simpa using heq
  have htrans : IsRegularUnitAt
      (P.equation w / P.equation z) w :=
    P.transition w z w (P.mem_chart w) hwChart
  have hunitW := htrans.mul hunitZatW
  have hratio : (P.equation w / P.equation z) * P.equation z =
      P.equation w := by
    field_simp [P.equation_ne_zero z]
  rw [hratio] at hunitW
  exact ⟨hwV, fun hsupp => hsupp.2 hunitW⟩

end Negativity
