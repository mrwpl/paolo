import Negativity.DegreeSemanticNormalizedEqualsSigned
import Negativity.DegreeQCartierNormalized

/-! The intrinsic Q-Cartier degree is the ordinary signed degree of any
positive Cartier multiple's associated rational section, divided by
that multiple. This holds on singular proper integral curves as well. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem qCartierAssociatedNormalizedDegree_eq_signedCartierRatio
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] (D : QWeilDivisor Y) (hD : IsQCartier D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (m : ℕ) (hm : 0 < m) (Q : CartierPresentation (m • D))
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x)) :
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    qCartierAssociatedNormalizedDegree D hD i sC hC =
      Q.associatedRationalSectionDegreeFrom i sC
        (i.base (genericPoint C)) (Q.mem_chart _) / (m : ℚ) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  rw [qCartierAssociatedNormalizedDegree_eq_presentation
    D hD i sC hC m hm Q hnormalY,
    Q.associatedNormalizedDegree_eq_signedCurveDegree i sC hC]

end Negativity
