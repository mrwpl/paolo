import Negativity.FiniteMapDegreeSemanticFieldRank
import Mathlib.LinearAlgebra.Dimension.Localization

/-! Equality of finite affine rank with the degree of the actual
generic function-field extension, including inseparable extensions. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

def dominantFunctionFieldAlgebra
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B) :
    Algebra B.functionField C.functionField :=
  (dominantFunctionFieldHom f hmap).toAlgebra

theorem dominant_affineRank_eq_functionFieldDegree
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) [Nonempty (f ⁻¹ᵁ U)] :
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
    letI : Algebra Γ(B, U) Γ(C, f ⁻¹ᵁ U) :=
      (f.app U).hom.toAlgebra
    Module.finrank B.functionField C.functionField =
      Module.finrank Γ(B, U) Γ(C, f ⁻¹ᵁ U) := by
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  letI : Algebra Γ(B, U) Γ(C, f ⁻¹ᵁ U) :=
    (f.app U).hom.toAlgebra
  letI : Algebra Γ(B, U) C.functionField :=
    ((C.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  letI : IsScalarTower Γ(B, U) B.functionField C.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => by
      exact (dominantFunctionFieldHom_affine_apply f hmap U r).symm
  letI : IsScalarTower Γ(B, U) Γ(C, f ⁻¹ᵁ U) C.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rfl
  letI : IsFractionRing Γ(B, U) B.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen B U hU
  letI : IsFractionRing Γ(C, f ⁻¹ᵁ U) C.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen C
      (f ⁻¹ᵁ U) hV
  exact IsFractionRing.finrank_eq Γ(B, U) B.functionField
    Γ(C, f ⁻¹ᵁ U) C.functionField

end Negativity
