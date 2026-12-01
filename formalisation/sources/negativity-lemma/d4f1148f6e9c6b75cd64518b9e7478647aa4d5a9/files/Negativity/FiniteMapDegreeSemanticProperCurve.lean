import Negativity.FiniteMapDegreeSemanticQIndexSign
import Negativity.CurveFiniteFibers

/-! A proper dominant map of integral curves is finite; consequently its
actual associated Cartier degree obeys the same positive scalar law. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDegree_properDominant_scalar
    {k : Type u} [Field k]
    {C B Y : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [IsIntegral B] [IsNoetherian B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (f : C ⟶ B) [IsProper f] (i : B ⟶ Y)
    (sB : B ⟶ Spec (.of k)) [IsProper sB]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hC : Order.krullDim C = 1)
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (y₀ : Y)
    (h₀B : i.base (genericPoint B) ∈ P.chart y₀)
    (h₀C : (f ≫ i).base (genericPoint C) ∈ P.chart y₀) :
    letI : IsFinite f := isFinite_of_dominant_proper_curves hC hB f hmap
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
    P.associatedRationalSectionDegreeFrom (f ≫ i) (f ≫ sB) y₀ h₀C =
      (Module.finrank B.functionField C.functionField : ℚ) *
        P.associatedRationalSectionDegreeFrom i sB y₀ h₀B := by
  letI : IsFinite f := isFinite_of_dominant_proper_curves hC hB f hmap
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  exact P.associatedDegree_finiteDominant_scalar
    f i sB hmap hC hB hnormal y₀ h₀B h₀C

end Negativity
