import Negativity.DegreeSemanticEffectiveTransitionOrder
import Negativity.DegreeSemanticPrincipalSingular

/-! The divisor of the pulled canonical section is the associated
rational-section divisor corrected by the principal divisor of the
generic local equation. Its local coefficients are orders of genuine
pullbacks of regular local equations. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

def CartierPresentation.canonicalPullbackDivisor
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (havoid : P.GenericImageAvoidsSupport i) :
    QWeilDivisor C :=
  let η := genericPoint C
  let y₀ := i.base η
  P.associatedRationalSectionDivisorFrom i y₀ (P.mem_chart y₀) +
    principalQWeilDivisor C
      (pullbackRegularUnitAt i η (P.equation y₀) havoid)

theorem CartierPresentation.canonicalPullbackDivisor_apply
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (havoid : P.GenericImageAvoidsSupport i)
    (c : C) :
    let y := i.base c
    let hy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
    let hu := P.equation_isRegularUnitAt_generic_of_avoids i havoid y hy
    ((P.canonicalPullbackDivisor i havoid : QWeilDivisor C) :
      AlgebraicCycle C ℚ) c =
      (C.ord (pullbackRegularUnitAt i (genericPoint C)
        (P.equation y) hu) c : ℚ) := by
  let η := genericPoint C
  let y₀ := i.base η
  let y := i.base c
  let hy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  let hu := P.equation_isRegularUnitAt_generic_of_avoids i havoid y hy
  have horder := P.associatedOrder_add_genericEquationOrder_eq_localEquationOrder
    i havoid c
  dsimp only at horder
  simp only [CartierPresentation.canonicalPullbackDivisor,
    AddSubgroup.coe_add, Function.locallyFinsuppWithin.coe_add,
    Pi.add_apply, P.associatedRationalSectionDivisorFrom_apply,
    principalQWeilDivisor_apply]
  exact_mod_cast horder

end Negativity
