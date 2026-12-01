import Negativity.DegreeSemanticNormalizedEqualsSigned
import Negativity.DegreeSemanticNormalCurve
import Negativity.DegreeSemanticPrincipalSingular
import Negativity.DegreeSemanticPositivity

/-! The associated line-bundle cocycle of a Cartier divisor on a singular
proper integral curve has the usual Weil degree. Principal rational
sections contribute zero degree, without a normality hypothesis. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDegree_id_eq_weilDegree_singular
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (hC : Order.krullDim C = 1)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ : C) (h₀ : genericPoint C ∈ P.chart y₀) :
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    P.associatedRationalSectionDegreeFrom (𝟙 C) sC y₀ h₀ =
      curveWeilDegree sC D := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  have hdiv := P.associatedDivisor_id_add_principal_eq y₀ h₀
  have hdeg := congrArg (curveWeilDegree sC) hdiv
  rw [curveWeilDegree_add] at hdeg
  change P.associatedRationalSectionDegreeFrom (𝟙 C) sC y₀ h₀ +
    principalCurveDegree sC (P.equation y₀) = curveWeilDegree sC D at hdeg
  rw [principalCurveDegree_proper_integral_curve k C sC hC (P.equation y₀)] at hdeg
  simpa using hdeg

theorem CartierPresentation.associatedNormalizedDegree_id_eq_weilDegree_singular
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (hC : Order.krullDim C = 1)
    (sC : C ⟶ Spec (.of k)) [IsProper sC] :
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    P.associatedNormalizedDegree (𝟙 C) sC hC = curveWeilDegree sC D := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  rw [P.associatedNormalizedDegree_eq_signedCurveDegree (𝟙 C) sC hC]
  exact P.associatedDegree_id_eq_weilDegree_singular hC sC
    (genericPoint C) (P.mem_chart _)

theorem CartierPresentation.associatedNormalizedDegree_id_nonneg_of_effective_singular
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (hC : Order.krullDim C = 1)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hD : Effective D) :
    0 ≤ P.associatedNormalizedDegree (𝟙 C) sC hC := by
  rw [P.associatedNormalizedDegree_id_eq_weilDegree_singular hC sC]
  exact curveWeilDegree_nonneg_of_effective sC D hD

end Negativity
