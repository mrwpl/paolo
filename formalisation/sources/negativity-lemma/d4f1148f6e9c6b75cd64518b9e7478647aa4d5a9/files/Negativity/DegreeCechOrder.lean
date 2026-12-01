import Negativity.CechPullback

/-! Pointwise Cartier transition orders on an integral curve. These use the
pulled-back unit cocycle, so divisor equations themselves need never be
restricted to a curve contained in their support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.generic_mem_chart_of_mem
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (c : C) (y : Y) (hy : i.base c ∈ P.chart y) :
    i.base (genericPoint C) ∈ P.chart y := by
  have hnonempty : Nonempty (i ⁻¹ᵁ P.chart y) := ⟨⟨c, hy⟩⟩
  exact ((genericPoint_spec C).mem_open_set_iff
    (i ⁻¹ᵁ P.chart y).isOpen).mpr (by simpa using hnonempty)

/-- The order of a pulled-back Cartier transition relative to a fixed
generic chart is independent of the chart chosen at the curve point. -/
theorem CartierPresentation.transitionPullback_order_chart_independent
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ y₁ y₂ : Y) (c : C)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (h₁ : i.base c ∈ P.chart y₁)
    (h₂ : i.base c ∈ P.chart y₂) :
    C.ord (P.transitionPullback i (genericPoint C) y₀ y₁ h₀
      (P.generic_mem_chart_of_mem i c y₁ h₁)) c =
    C.ord (P.transitionPullback i (genericPoint C) y₀ y₂ h₀
      (P.generic_mem_chart_of_mem i c y₂ h₂)) c := by
  let η := genericPoint C
  let hη₁ := P.generic_mem_chart_of_mem i c y₁ h₁
  let hη₂ := P.generic_mem_chart_of_mem i c y₂ h₂
  have hunit : IsRegularUnitAt
      (P.transitionPullback i η y₁ y₂ hη₁ hη₂) c := by
    rw [P.transitionPullback_eq i η c y₁ y₂ hη₁ hη₂ h₁ h₂]
    exact P.transitionPullback_isRegularUnitAt i c y₁ y₂ h₁ h₂
  have hz : C.ord (P.transitionPullback i η y₁ y₂ hη₁ hη₂) c = 0 :=
    hunit.ord_eq_zero
  have hcocycle := P.transitionPullback_cocycle i η y₀ y₁ y₂ h₀ hη₁ hη₂
  have hmul := C.ord_mul
    (P.transitionPullback_ne_zero i η y₀ y₁ h₀ hη₁)
    (P.transitionPullback_ne_zero i η y₁ y₂ hη₁ hη₂)
    (x := c)
  rw [hcocycle, hz, add_zero] at hmul
  exact hmul.symm

end Negativity
