import Negativity.DegreeCechOrder
import Negativity.PrincipalSupport

/-! The Weil divisor of a pulled-back Cartier transition cocycle relative to
one generic trivialization. This construction uses units on overlaps and
remains meaningful when the entire curve is in the original divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

/-- Local coefficient of the pulled-back Cartier line bundle relative to
the generic chart centered at the image of the curve's generic point. -/
def CartierPresentation.curveCechOrder
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C) : ℤ :=
  let η := genericPoint C
  let y₀ := i.base η
  let y := i.base c
  C.ord (P.transitionPullback i η y₀ y (P.mem_chart y₀)
    (P.generic_mem_chart_of_mem i c y (P.mem_chart y))) c

/-- On a pulled-back Cartier chart, all coefficients come from one fixed
rational transition function. -/
theorem CartierPresentation.curveCechOrder_eq_on_chart
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y : Y) {c : C} (hc : i.base c ∈ P.chart y) :
    P.curveCechOrder i c =
      C.ord (P.transitionPullback i (genericPoint C)
        (i.base (genericPoint C)) y
        (P.mem_chart (i.base (genericPoint C)))
        (P.generic_mem_chart_of_mem i c y hc)) c := by
  unfold curveCechOrder
  exact P.transitionPullback_order_chart_independent i
    (i.base (genericPoint C)) (i.base c) y c
    (P.mem_chart (i.base (genericPoint C)))
    (P.mem_chart (i.base c)) hc

/-- The curve Čech coefficient is locally supported on a finite principal
order set, hence defines a genuine codimension-one Weil divisor. -/
def CartierPresentation.curveCechDivisor
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) : QWeilDivisor C := by
  let E : AlgebraicCycle C ℚ := {
    toFun := fun c => (P.curveCechOrder i c : ℚ)
    supportWithinDomain' := by simp
    supportLocallyFiniteWithinDomain' := by
      intro z _
      let U : C.Opens := i ⁻¹ᵁ P.chart (i.base z)
      let hU : i.base z ∈ P.chart (i.base z) := P.mem_chart (i.base z)
      let t : C.functionField :=
        P.transitionPullback i (genericPoint C)
          (i.base (genericPoint C)) (i.base z)
          (P.mem_chart (i.base (genericPoint C)))
          (P.generic_mem_chart_of_mem i z (i.base z) hU)
      refine ⟨(U : Set C), U.isOpen.mem_nhds hU, ?_⟩
      apply (finite_principal_order_support_all C t).subset
      intro c hc
      rcases hc with ⟨hcU, hcE⟩
      have heq : P.curveCechOrder i c = C.ord t c :=
        P.curveCechOrder_eq_on_chart i (i.base z) hcU
      simp only [Function.mem_support, Set.mem_ofPred_eq, ne_eq] at hcE ⊢
      change (P.curveCechOrder i c : ℚ) ≠ 0 at hcE
      exact fun hz => hcE (by simp [heq, hz]) }
  refine ⟨E, ?_⟩
  intro c hc
  by_contra hco
  have hz : P.curveCechOrder i c = 0 :=
    C.ord_eq_zero_of_coheight_neq_one hco _
  change (P.curveCechOrder i c : ℚ) ≠ 0 at hc
  exact hc (by simp [hz])

end Negativity
