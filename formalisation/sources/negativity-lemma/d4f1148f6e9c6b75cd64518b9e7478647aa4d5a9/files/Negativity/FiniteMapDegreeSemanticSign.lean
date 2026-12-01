import Negativity.FiniteMapDegreeSemanticAssociatedDegree
import Negativity.NormalizationFiniteGenericFieldGlobal

/-! The finite-map scalar is strictly positive over every field, hence
pullback preserves and reflects nonnegative signed Cartier degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteDominant_functionField_degree_pos_global
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint B) :
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
    0 < (Module.finrank B.functionField C.functionField : ℚ) := by
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  obtain ⟨U, hU, hne⟩ := exists_nonempty_affineOpen B
  letI : Nonempty U := hne
  have hp := finiteDominant_functionField_degree_pos f hmap U hU
  exact_mod_cast hp

theorem CartierPresentation.associatedDegree_finiteDominant_nonneg_iff
    {k : Type u} [Field k]
    {C B Y : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [IsIntegral B] [IsNoetherian B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (f : C ⟶ B) [IsFinite f] (i : B ⟶ Y)
    (sB : B ⟶ Spec (.of k)) [IsProper sB]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hC : Order.krullDim C = 1)
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (y₀ : Y)
    (h₀B : i.base (genericPoint B) ∈ P.chart y₀)
    (h₀C : (f ≫ i).base (genericPoint C) ∈ P.chart y₀) :
    0 ≤ P.associatedRationalSectionDegreeFrom (f ≫ i) (f ≫ sB) y₀ h₀C ↔
      0 ≤ P.associatedRationalSectionDegreeFrom i sB y₀ h₀B := by
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  rw [P.associatedDegree_finiteDominant_scalar
    f i sB hmap hC hB hnormal y₀ h₀B h₀C]
  exact mul_nonneg_iff_of_pos_left
    (finiteDominant_functionField_degree_pos_global f hmap)

end Negativity
