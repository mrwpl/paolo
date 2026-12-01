import Negativity.DegreeCartierNegationDegree
import Negativity.DegreeQCartierNormalized

/-! Negation reverses the intrinsic choice-independent Q-Cartier degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private theorem CartierPresentation.associatedNormalizedDegree_cast
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D E : QWeilDivisor Y}
    (h : D = E) (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    (h ▸ P).associatedNormalizedDegree i sC hC =
      P.associatedNormalizedDegree i sC hC := by
  cases h
  rfl

theorem qCartierAssociatedNormalizedDegree_neg
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (hD : IsQCartier D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    qCartierAssociatedNormalizedDegree (-D) hD.neg i sC hC =
      -qCartierAssociatedNormalizedDegree D hD i sC hC := by
  let hD' : IsQCartier D := hD
  obtain ⟨n, hn, ⟨P⟩⟩ := hD
  have hdiv : n • (-D) = -(n • D) := by rw [smul_neg]
  let Q : CartierPresentation (n • -D) := hdiv.symm ▸ P.neg
  rw [qCartierAssociatedNormalizedDegree_eq_presentation D hD' i sC hC
    n hn P hnormalY]
  rw [qCartierAssociatedNormalizedDegree_eq_presentation (-D) hD'.neg i sC hC
    n hn Q hnormalY]
  change Q.associatedNormalizedDegree i sC hC / (n : ℚ) =
    -(P.associatedNormalizedDegree i sC hC / (n : ℚ))
  have hQ : Q.associatedNormalizedDegree i sC hC =
      P.neg.associatedNormalizedDegree i sC hC := by
    exact CartierPresentation.associatedNormalizedDegree_cast
      hdiv.symm P.neg i sC hC
  rw [hQ]
  rw [P.neg_associatedNormalizedDegree i sC hC, neg_div]

end Negativity
