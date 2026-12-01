import Negativity.FiniteMapDegreeSemanticQIndex

/-! The Q-Cartier denominator-normalized signed degree has the same sign
after finite dominant pullback, including inseparable maps. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDegree_finiteDominant_qIndex_nonneg_iff
    {k : Type u} [Field k]
    {C B Y : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [IsIntegral B] [IsNoetherian B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (n : ℕ) (hn : 0 < n)
    (P : CartierPresentation (n • D))
    (f : C ⟶ B) [IsFinite f] (i : B ⟶ Y)
    (sB : B ⟶ Spec (.of k)) [IsProper sB]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hC : Order.krullDim C = 1)
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (y₀ : Y)
    (h₀B : i.base (genericPoint B) ∈ P.chart y₀)
    (h₀C : (f ≫ i).base (genericPoint C) ∈ P.chart y₀) :
    0 ≤ P.associatedRationalSectionDegreeFrom (f ≫ i) (f ≫ sB) y₀ h₀C / (n : ℚ) ↔
      0 ≤ P.associatedRationalSectionDegreeFrom i sB y₀ h₀B / (n : ℚ) := by
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  rw [P.associatedDegree_finiteDominant_qIndex n hn
    f i sB hmap hC hB hnormal y₀ h₀B h₀C]
  exact mul_nonneg_iff_of_pos_left
    (finiteDominant_functionField_degree_pos_global f hmap)

end Negativity
