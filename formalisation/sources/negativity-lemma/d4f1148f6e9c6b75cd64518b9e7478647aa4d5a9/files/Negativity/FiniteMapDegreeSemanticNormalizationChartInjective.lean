import Negativity.FiniteMapDegreeSemanticNormalizationChartGerm

/-! The normalized affine chart map induced by a dominant curve map is
injective, since it is the restriction of an embedding of function fields. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationActualChartMap_injective
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Function.Injective (dominantNormalizationActualChartMap f hmap U hU) := by
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  letI : Nonempty V := dominant_preimage_nonempty f hmap U
  letI : Algebra Γ(B, U) Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U) :=
    ((normalizeMap B).app U).hom.toAlgebra
  letI : Algebra Γ(C, V) Γ(normalizeScheme C, (normalizeMap C) ⁻¹ᵁ V) :=
    ((normalizeMap C).app V).hom.toAlgebra
  let eB := normalizationChartIntegralClosureEquiv B U hU
  let eC := normalizationChartIntegralClosureEquiv C V hV
  intro a b hab
  apply eB.injective
  apply Subtype.ext
  apply dominantFunctionFieldHom_injective f hmap
  calc
    dominantFunctionFieldHom f hmap ((eB a :
      integralClosure Γ(B, U) B.functionField) : B.functionField) =
      ((eC (dominantNormalizationActualChartMap f hmap U hU a) :
        integralClosure Γ(C, V) C.functionField) : C.functionField) :=
          (dominantNormalizationActualChartMap_generic f hmap U hU a).symm
    _ = ((eC (dominantNormalizationActualChartMap f hmap U hU b) :
        integralClosure Γ(C, V) C.functionField) : C.functionField) := by rw [hab]
    _ = dominantFunctionFieldHom f hmap ((eB b :
      integralClosure Γ(B, U) B.functionField) : B.functionField) :=
          dominantNormalizationActualChartMap_generic f hmap U hU b

end Negativity
