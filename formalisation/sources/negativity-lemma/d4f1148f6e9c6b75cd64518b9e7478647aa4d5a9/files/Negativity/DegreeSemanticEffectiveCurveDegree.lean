import Negativity.DegreeSemanticCanonicalEffective
import Negativity.DegreeSemanticNormalizedEqualsSigned
import Negativity.DegreeSemanticPositivity

/-! Restricting an effective Cartier divisor to an integral proper curve
whose generic image avoids its support has nonnegative genuine
associated-sheaf degree. The principal correction has degree zero even
when the curve is singular. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_eq_canonicalPullbackDegree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : P.GenericImageAvoidsSupport i) :
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    P.associatedNormalizedDegree i sC hC =
      curveWeilDegree sC (P.canonicalPullbackDivisor i havoid) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  let η := genericPoint C
  let y₀ := i.base η
  let u₀ := pullbackRegularUnitAt i η (P.equation y₀) havoid
  change P.associatedNormalizedDegree i sC hC = curveWeilDegree sC
    (P.associatedRationalSectionDivisorFrom i y₀ (P.mem_chart y₀) +
      principalQWeilDivisor C u₀)
  rw [curveWeilDegree_add]
  change P.associatedNormalizedDegree i sC hC =
    P.associatedRationalSectionDegreeFrom i sC y₀
      (P.mem_chart y₀) + principalCurveDegree sC u₀
  rw [principalCurveDegree_proper_integral_curve k C sC hC u₀]
  have hsign := P.associatedNormalizedDegree_eq_signedCurveDegree i sC hC
  dsimp only at hsign
  simpa using hsign

theorem CartierPresentation.associatedNormalizedDegree_nonneg_of_effective_genericAvoid
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hD : Effective D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : P.GenericImageAvoidsSupport i) :
    0 ≤ P.associatedNormalizedDegree i sC hC := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  rw [P.associatedNormalizedDegree_eq_canonicalPullbackDegree i sC hC havoid]
  exact curveWeilDegree_nonneg_of_effective sC _
    (P.canonicalPullbackDivisor_effective hnormalY hD i havoid)

end Negativity
