import Negativity.ProjectivitySemanticCartier

/-!
The projectivity interface's Cartier witness has an honest regular-unit
cocycle on every normal variety in the target statement.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem IsProjectiveMorphism.exists_ample_CartierPresentation
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    (f : Y ⟶ X) [IsProjectiveMorphism f] :
    ∃ A : QWeilDivisor Y,
      Nonempty (CartierPresentation A) ∧ IsRelativelyAmpleCartier f A := by
  obtain ⟨A, hA, hamp⟩ := IsProjectiveMorphism.exists_ample_cartier (f := f)
  exact ⟨A, hA.exists_CartierPresentation_of_normal
    (IsNormalVariety.integrallyClosed_stalk sY), hamp⟩

end Negativity
