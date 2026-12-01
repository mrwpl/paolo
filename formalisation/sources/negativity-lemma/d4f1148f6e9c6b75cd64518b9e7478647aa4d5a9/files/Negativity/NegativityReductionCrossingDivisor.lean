import Negativity.NegativityReductionCrossingOrder
import Negativity.DegreeSemanticCanonicalPullbackDivisor

/-! One genuine crossing point, witnessed by a nonunit pulled Cartier
equation, makes the canonical pulled divisor nonzero on an arbitrary
integral curve, including a singular curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.canonicalPullbackDivisor_ne_zero_of_nonunit_crossing
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (havoid : P.GenericImageAvoidsSupport i)
    (c : C) (hc : coheight c = 1)
    (U : Y.Opens) (hy : i.base c ∈ U) (a : Γ(Y, U))
    (ha : (letI : Nonempty U := ⟨⟨i.base c, hy⟩⟩
      Y.germToFunctionField U a) = P.equation (i.base c))
    (hnotunit : ¬ IsUnit (i.stalkMap c
      (Y.presheaf.germ U (i.base c) hy a))) :
    P.canonicalPullbackDivisor i havoid ≠ 0 := by
  let y := i.base c
  let hychart := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  let hu := P.equation_isRegularUnitAt_generic_of_avoids
    i havoid y hychart
  have hord : 0 < C.ord
      (pullbackRegularUnitAt i (genericPoint C) (P.equation y) hu) c :=
    pullbackRegularUnitAt_generic_order_pos_of_nonunit_germ
      i c hc (P.equation y) hu U hy a ha hnotunit
  have hcoeff : 0 <
      (((P.canonicalPullbackDivisor i havoid : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c) := by
    have h := P.canonicalPullbackDivisor_apply i havoid c
    dsimp only at h
    rw [h]
    exact_mod_cast hord
  intro hzero
  rw [hzero] at hcoeff
  simp at hcoeff

end Negativity
