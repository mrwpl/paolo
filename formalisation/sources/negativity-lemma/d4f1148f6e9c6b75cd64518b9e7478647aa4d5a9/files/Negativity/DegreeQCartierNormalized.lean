import Negativity.DegreeNormalizedChoice

/-! An intrinsic signed normalized transition degree for a Q-Cartier
Q-divisor on a proper integral curve. Independence from the chosen positive
Cartier index and honest presentation is proved below. Its identification
with a categorical line-bundle degree remains a separate semantic theorem. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The signed normalized transition degree, divided by a positive Cartier
index, of a Q-Cartier Q-divisor on a proper integral curve. -/
def qCartierAssociatedNormalizedDegree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] (D : QWeilDivisor Y) (hD : IsQCartier D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) : ℚ := by
  let n := Classical.choose hD
  let hn := (Classical.choose_spec hD).1
  let P : CartierPresentation (n • D) :=
    Classical.choice (Classical.choose_spec hD).2
  exact P.associatedNormalizedDegree i sC hC / (n : ℚ)

/-- Every genuine positive Cartier presentation computes the intrinsic
normalized rational degree; the choice in the definition is immaterial. -/
theorem qCartierAssociatedNormalizedDegree_eq_presentation
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] (D : QWeilDivisor Y) (hD : IsQCartier D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (m : ℕ) (hm : 0 < m) (Q : CartierPresentation (m • D))
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x)) :
    qCartierAssociatedNormalizedDegree D hD i sC hC =
      Q.associatedNormalizedDegree i sC hC / (m : ℚ) := by
  unfold qCartierAssociatedNormalizedDegree
  let n := Classical.choose hD
  let hn := (Classical.choose_spec hD).1
  let P : CartierPresentation (n • D) :=
    Classical.choice (Classical.choose_spec hD).2
  exact qCartier_associatedNormalizedDegree_ratio_independent
    hnormalY n m hn hm P Q i sC hC

end Negativity
