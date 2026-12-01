import Negativity.FiniteMapDegreeSemanticIntegralClosureMap
import Negativity.FiniteMapDegreeSemanticFieldRankEquality

/-! The generic field embedding of a dominant curve morphism restricts
on an affine chart to an algebra map between the two intrinsic
normalization rings. This is the local map needed to glue normalizations. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

def dominantNormalizationChartMap
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    let A := Γ(B, U)
    let R := Γ(C, f ⁻¹ᵁ U)
    letI : Algebra A R := (f.app U).hom.toAlgebra
    letI : Algebra A B.functionField := (B.germToFunctionField U).hom.toAlgebra
    letI : Algebra R C.functionField :=
      (C.germToFunctionField (f ⁻¹ᵁ U)).hom.toAlgebra
    letI : Algebra A C.functionField :=
      ((C.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
    letI : IsScalarTower A R C.functionField :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    integralClosure A B.functionField →ₐ[A]
      integralClosure R C.functionField := by
  let A := Γ(B, U)
  let R := Γ(C, f ⁻¹ᵁ U)
  letI : Algebra A R := (f.app U).hom.toAlgebra
  letI : Algebra A B.functionField := (B.germToFunctionField U).hom.toAlgebra
  letI : Algebra R C.functionField :=
    (C.germToFunctionField (f ⁻¹ᵁ U)).hom.toAlgebra
  letI : Algebra A C.functionField :=
    ((C.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  letI : IsScalarTower A R C.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : B.functionField →ₐ[A] C.functionField :=
    { dominantFunctionFieldHom f hmap with
      commutes' := fun r => dominantFunctionFieldHom_affine_apply f hmap U r }
  exact integralClosureMapTowerTop A R B.functionField C.functionField g

end Negativity
