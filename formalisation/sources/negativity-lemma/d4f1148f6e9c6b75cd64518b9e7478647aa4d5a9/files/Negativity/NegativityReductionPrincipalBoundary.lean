import Negativity.NegativityReductionPrincipalTwist
import Negativity.DegreeSemanticEffectiveCurveStrict

/-! An effective principal twist with an actual zero on a contracted curve
certifies positive degree for the original Cartier class.  The twist preserves
the line-bundle transition cocycle, so this argument never assigns degrees to
the separated positive or negative Weil parts. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_pos_of_effective_principal_boundary
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : Y.functionField) (hh : h ≠ 0)
    (heff : Effective (D + principalQWeilDivisor Y h))
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : (P.addPrincipal h hh).GenericImageAvoidsSupport i)
    (hzero :
      letI : IsNoetherian C := noetherian_of_proper_over_field C sC
      (P.addPrincipal h hh).canonicalPullbackDivisor i havoid ≠ 0) :
    0 < P.associatedNormalizedDegree i sC hC := by
  rw [← P.addPrincipal_associatedNormalizedDegree h hh i sC hC]
  exact (P.addPrincipal h hh).associatedNormalizedDegree_pos_of_effective_genericAvoid_zero
    hnormalY heff i sC hC havoid hzero

theorem qCartierAssociatedNormalizedDegree_pos_of_effective_principal_boundary
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C] (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D))
    (h : Y.functionField) (hh : h ≠ 0)
    (heff : Effective ((n • D) + principalQWeilDivisor Y h))
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : (P.addPrincipal h hh).GenericImageAvoidsSupport i)
    (hzero :
      letI : IsNoetherian C := noetherian_of_proper_over_field C sC
      (P.addPrincipal h hh).canonicalPullbackDivisor i havoid ≠ 0) :
    0 < qCartierAssociatedNormalizedDegree D hD i sC hC := by
  rw [qCartierAssociatedNormalizedDegree_eq_presentation
    D hD i sC hC n hn P hnormalY]
  exact div_pos
    (P.associatedNormalizedDegree_pos_of_effective_principal_boundary
      hnormalY h hh heff i sC hC havoid hzero)
    (by positivity)

end Negativity
