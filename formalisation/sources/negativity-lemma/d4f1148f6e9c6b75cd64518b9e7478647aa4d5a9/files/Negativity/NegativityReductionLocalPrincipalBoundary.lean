import Negativity.NegativityReductionPrincipalTwist
import Negativity.NegativityReductionLocalEffective

/-! Local principal adjustment: coefficientwise effectivity need only hold
near the curve image.  This is the exact numerical bridge needed if a base
function is chosen on an affine neighborhood of an exceptional center. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_pos_of_local_principal_boundary
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V →
      0 ≤ (((D + principalQWeilDivisor Y h : QWeilDivisor Y) :
        AlgebraicCycle Y ℚ) w))
    (i : C ⟶ Y) (himage : ∀ c : C, i.base c ∈ V)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : (P.addPrincipal h hh).GenericImageAvoidsSupport i)
    (hzero :
      letI : IsNoetherian C := noetherian_of_proper_over_field C sC
      (P.addPrincipal h hh).canonicalPullbackDivisor i havoid ≠ 0) :
    0 < P.associatedNormalizedDegree i sC hC := by
  rw [← P.addPrincipal_associatedNormalizedDegree h hh i sC hC]
  exact (P.addPrincipal h hh).associatedNormalizedDegree_pos_of_effective_on_open
    hnormalY V heffV i himage sC hC havoid hzero

theorem qCartierAssociatedNormalizedDegree_pos_of_local_principal_boundary
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral C] (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D))
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens)
    (heffV : ∀ w : Y, w ∈ V →
      0 ≤ ((((n • D) + principalQWeilDivisor Y h : QWeilDivisor Y) :
        AlgebraicCycle Y ℚ) w))
    (i : C ⟶ Y) (himage : ∀ c : C, i.base c ∈ V)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : (P.addPrincipal h hh).GenericImageAvoidsSupport i)
    (hzero :
      letI : IsNoetherian C := noetherian_of_proper_over_field C sC
      (P.addPrincipal h hh).canonicalPullbackDivisor i havoid ≠ 0) :
    0 < qCartierAssociatedNormalizedDegree D hD i sC hC := by
  rw [qCartierAssociatedNormalizedDegree_eq_presentation
    D hD i sC hC n hn P hnormalY]
  exact div_pos
    (P.associatedNormalizedDegree_pos_of_local_principal_boundary
      hnormalY h hh V heffV i himage sC hC havoid hzero)
    (by positivity)

end Negativity
