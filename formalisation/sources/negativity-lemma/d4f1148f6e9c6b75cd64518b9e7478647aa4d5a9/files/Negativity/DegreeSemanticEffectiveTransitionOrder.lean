import Negativity.DegreeSemanticEffectiveLocalOrder
import Negativity.DegreeAssociatedSigned
import Negativity.DegreePullbackUnitProducts

/-! The pulled local Cartier equation differs from the generic chosen
equation by the actual associated-sheaf transition. Consequently its
order is the associated rational-section order plus a principal order. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedOrder_add_genericEquationOrder_eq_localEquationOrder
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (havoid : P.GenericImageAvoidsSupport i)
    (c : C) :
    let η := genericPoint C
    let y₀ := i.base η
    let y := i.base c
    let hy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
    let hu := P.equation_isRegularUnitAt_generic_of_avoids i havoid y hy
    P.associatedRationalSectionOrderFrom i y₀ (P.mem_chart y₀) c +
      C.ord (pullbackRegularUnitAt i η (P.equation y₀) havoid) c =
        C.ord (pullbackRegularUnitAt i η (P.equation y) hu) c := by
  let η := genericPoint C
  let y₀ := i.base η
  let y := i.base c
  let hy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  let hu := P.equation_isRegularUnitAt_generic_of_avoids i havoid y hy
  let t := P.transitionPullback i η y₀ y (P.mem_chart y₀) hy
  let u₀ := pullbackRegularUnitAt i η (P.equation y₀) havoid
  let u := pullbackRegularUnitAt i η (P.equation y) hu
  have hratio : (P.equation y₀ / P.equation y) * P.equation y =
      P.equation y₀ := by
    field_simp [P.equation_ne_zero y]
  have hprod : IsRegularUnitAt
      ((P.equation y₀ / P.equation y) * P.equation y) y₀ := by
    rw [hratio]
    exact havoid
  have hmul := pullbackRegularUnitAt_mul i η
    (P.equation y₀ / P.equation y) (P.equation y)
    (P.transition y₀ y y₀ (P.mem_chart y₀) hy) hu hprod
  have hcongr := pullbackRegularUnitAt_congr i η hratio hprod havoid
  have hmul' : u₀ = t * u := hcongr.symm.trans hmul
  have ht : t ≠ 0 :=
    P.transitionPullback_ne_zero i η y₀ y (P.mem_chart y₀) hy
  have hu_ne : u ≠ 0 := pullbackRegularUnitAt_ne_zero i η _ hu
  have hOrd : C.ord u₀ c = C.ord t c + C.ord u c := by
    rw [hmul', C.ord_mul ht hu_ne]
  have hAssoc : P.associatedRationalSectionOrderFrom i y₀
      (P.mem_chart y₀) c = -C.ord t c := by
    rw [P.associatedRationalSectionOrderFrom_eq_neg]
    rfl
  change P.associatedRationalSectionOrderFrom i y₀
    (P.mem_chart y₀) c + C.ord u₀ c = C.ord u c
  rw [hAssoc]
  omega

end Negativity
