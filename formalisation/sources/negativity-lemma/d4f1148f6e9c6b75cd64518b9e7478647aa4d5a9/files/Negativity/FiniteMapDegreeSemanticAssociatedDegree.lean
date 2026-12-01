import Negativity.FiniteMapDegreeSemanticAssociatedGlobal
import Negativity.FiniteMapDegreeSemanticFieldPositive

/-! The finite-map law stated directly for the project's signed degree of
the genuine associated Cartier sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDegree_finiteDominant_scalar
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
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
    P.associatedRationalSectionDegreeFrom (f ≫ i) (f ≫ sB) y₀ h₀C =
      (Module.finrank B.functionField C.functionField : ℚ) *
        P.associatedRationalSectionDegreeFrom i sB y₀ h₀B := by
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  exact P.associatedDivisor_finiteDominant_degree
    f i sB hmap hC hB hnormal y₀ h₀B h₀C

end Negativity
