import Negativity.DegreeSemanticEffectiveQCurveDegree
import Negativity.DegreeSemanticStrictPositivity

/-! An effective Cartier divisor has strictly positive intersection with
a proper integral curve if its pulled canonical section has a zero on
that curve. The zero divisor is the actual Cartier pullback divisor,
including on singular curves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_pos_of_effective_genericAvoid_zero
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hD : Effective D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (havoid : P.GenericImageAvoidsSupport i)
    (hzero :
      letI : IsNoetherian C := noetherian_of_proper_over_field C sC
      P.canonicalPullbackDivisor i havoid ≠ 0) :
    0 < P.associatedNormalizedDegree i sC hC := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  rw [P.associatedNormalizedDegree_eq_canonicalPullbackDegree i sC hC havoid]
  exact curveWeilDegree_pos_of_effective_ne_zero sC hC _
    (P.canonicalPullbackDivisor_effective hnormalY hD i havoid) hzero

theorem qCartierAssociatedNormalizedDegree_pos_of_effective_genericAvoid_zero
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (heff : Effective D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D))
    (havoid : P.GenericImageAvoidsSupport i)
    (hzero :
      letI : IsNoetherian C := noetherian_of_proper_over_field C sC
      P.canonicalPullbackDivisor i havoid ≠ 0) :
    0 < qCartierAssociatedNormalizedDegree D hD i sC hC := by
  rw [qCartierAssociatedNormalizedDegree_eq_presentation
    D hD i sC hC n hn P hnormalY]
  exact div_pos
    (P.associatedNormalizedDegree_pos_of_effective_genericAvoid_zero
      hnormalY (effective_nsmul_qWeilDivisor D heff n)
      i sC hC havoid hzero)
    (by positivity)

end Negativity
