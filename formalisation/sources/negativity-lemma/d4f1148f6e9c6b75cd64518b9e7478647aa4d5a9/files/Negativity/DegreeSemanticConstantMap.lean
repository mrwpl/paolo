import Negativity.DegreeAssociatedSigned
import Negativity.DegreePullbackUnitGroup

/-! A Cartier line bundle is trivial on a chart. Consequently its degree
vanishes on every proper curve whose image lies in that chart, including
constant maps. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.transitionPullback_self
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C)
    (y : Y) (hy : i.base c ∈ P.chart y) :
    P.transitionPullback i c y y hy hy = 1 := by
  unfold CartierPresentation.transitionPullback
  have hq : P.equation y / P.equation y = 1 :=
    div_self (P.equation_ne_zero y)
  have hunit : IsRegularUnitAt (1 : Y.functionField) (i.base c) := by
    simpa only [hq] using P.transition y y (i.base c) hy hy
  simpa only [hq] using pullbackRegularUnitAt_one i c hunit

/-- The generic-chart rational-section order is zero at every point whose
image lies in that same Cartier chart. -/
theorem CartierPresentation.associatedOrder_zero_of_image_mem_chart
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (y : Y)
    (hall : ∀ c : C, i.base c ∈ P.chart y) (c : C) :
    P.associatedRationalSectionOrderFrom i y (hall (genericPoint C)) c = 0 := by
  let h₀ := hall (genericPoint C)
  let hc := hall c
  let hη := P.generic_mem_chart_of_mem i c y hc
  have hchart := P.curveCechOrderFrom_eq_on_chart i y h₀ y hc
  have hself := P.transitionPullback_self i (genericPoint C) y h₀
  calc
    P.associatedRationalSectionOrderFrom i y h₀ c =
        -P.curveCechOrderFrom i y h₀ c :=
      P.associatedRationalSectionOrderFrom_eq_neg i y h₀ c
    _ = -C.ord (P.transitionPullback i (genericPoint C) y y h₀ hη) c :=
      congrArg Neg.neg hchart
    _ = 0 := by
      rw [hself]
      simp [schemeOrd_one]

/-- The signed rational-section divisor vanishes when the entire curve
maps into one Cartier trivialization chart. -/
theorem CartierPresentation.associatedDivisor_zero_of_image_mem_chart
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (y : Y)
    (hall : ∀ c : C, i.base c ∈ P.chart y) :
    P.associatedRationalSectionDivisorFrom i y (hall (genericPoint C)) = 0 := by
  ext c
  rw [P.associatedRationalSectionDivisorFrom_apply]
  rw [P.associatedOrder_zero_of_image_mem_chart i y hall c]
  simp

/-- In particular, the signed degree is zero on any proper integral
curve whose map lands in a single Cartier chart. Constant maps satisfy
this hypothesis by choosing the chart centered at their image point. -/
theorem CartierPresentation.associatedDegree_zero_of_image_mem_chart
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y : Y) (hall : ∀ c : C, i.base c ∈ P.chart y) :
    P.associatedRationalSectionDegreeFrom i sC y (hall (genericPoint C)) = 0 := by
  unfold CartierPresentation.associatedRationalSectionDegreeFrom
  rw [P.associatedDivisor_zero_of_image_mem_chart i y hall]
  exact curveWeilDegree_zero sC

end Negativity
