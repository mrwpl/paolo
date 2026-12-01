import Negativity.DegreeSemanticCanonicalPullbackDivisor
import Negativity.DegreeSemanticEffectiveLocalOrder

/-! The canonical section of an effective Cartier divisor restricts to
an effective divisor on every integral curve whose generic image avoids
its support, even when the curve map is not dominant. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.canonicalPullbackDivisor_effective
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hD : Effective D)
    (i : C ⟶ Y) (havoid : P.GenericImageAvoidsSupport i) :
    Effective (P.canonicalPullbackDivisor i havoid) := by
  intro c
  by_cases hc : coheight c = 1
  · rw [P.canonicalPullbackDivisor_apply i havoid c]
    exact_mod_cast P.effective_localEquation_pulledOrder_nonneg
      hnormalY hD i havoid c hc
  · have hz : (((P.canonicalPullbackDivisor i havoid : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c) = 0 := by
      by_contra hne
      have hco : coheight c = 1 :=
        (P.canonicalPullbackDivisor i havoid).property hne
      exact hc hco
    rw [hz]

end Negativity
