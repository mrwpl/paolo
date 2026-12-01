import Negativity.DegreeCechOrder

/-! Change of generic trivialization for the Cartier transition cocycle on
an integral curve. The change is the principal order function of one
nonzero rational function, allowing degree independence once principal
degree zero is available. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Cartier transition order measured from a chosen chart at the image of
the curve's generic point. -/
def CartierPresentation.curveCechOrderFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) : ℤ :=
  C.ord (P.transitionPullback i (genericPoint C) y₀ (i.base c) h₀
    (P.generic_mem_chart_of_mem i c (i.base c) (P.mem_chart (i.base c)))) c

/-- On any pulled-back chart, the coefficient from a generic trivialization
is the order of a single rational transition function. -/
theorem CartierPresentation.curveCechOrderFrom_eq_on_chart
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (y : Y) {c : C} (hc : i.base c ∈ P.chart y) :
    P.curveCechOrderFrom i y₀ h₀ c =
      C.ord (P.transitionPullback i (genericPoint C) y₀ y h₀
        (P.generic_mem_chart_of_mem i c y hc)) c := by
  unfold curveCechOrderFrom
  exact P.transitionPullback_order_chart_independent i y₀
    (i.base c) y c h₀ (P.mem_chart (i.base c)) hc

/-- Changing generic charts changes each coefficient by the order of one
principal rational function on the curve. -/
theorem CartierPresentation.curveCechOrderFrom_change
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ y₁ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (h₁ : i.base (genericPoint C) ∈ P.chart y₁)
    (c : C) :
    P.curveCechOrderFrom i y₀ h₀ c =
      C.ord (P.transitionPullback i (genericPoint C)
        y₀ y₁ h₀ h₁) c +
      P.curveCechOrderFrom i y₁ h₁ c := by
  let η := genericPoint C
  let y₂ := i.base c
  let h₂ := P.generic_mem_chart_of_mem i c y₂ (P.mem_chart y₂)
  have hcocycle := P.transitionPullback_cocycle i η y₀ y₁ y₂ h₀ h₁ h₂
  have hmul := C.ord_mul
    (P.transitionPullback_ne_zero i η y₀ y₁ h₀ h₁)
    (P.transitionPullback_ne_zero i η y₁ y₂ h₁ h₂)
    (x := c)
  rw [hcocycle] at hmul
  exact hmul

end Negativity
