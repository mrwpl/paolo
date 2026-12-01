import Negativity.FiniteMapDegreeSemanticNormalizationFieldChoice

/-! The actual local normalization-lift map induces the original function-
field embedding on generic germs of all normalized regular sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationActualChartMap_genericGerm
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U)) :
    let V := f ⁻¹ᵁ U
    let hV : IsAffineOpen V := hU.preimage f
    letI : Nonempty V := dominant_preimage_nonempty f hmap U
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
    letI : Nonempty ((normalizeMap C) ⁻¹ᵁ V) :=
      normalizeMap_preimage_nonempty C V
    letI : Nonempty ((normalizeMap B) ⁻¹ᵁ U) :=
      normalizeMap_preimage_nonempty B U
    (normalizeFunctionFieldEquiv_of_affineOpen C V hV)
      (((normalizeScheme C).germToFunctionField ((normalizeMap C) ⁻¹ᵁ V)).hom
        (dominantNormalizationActualChartMap f hmap U hU s)) =
      dominantFunctionFieldHom f hmap
        ((normalizeFunctionFieldEquiv_of_affineOpen B U hU)
          (((normalizeScheme B).germToFunctionField ((normalizeMap B) ⁻¹ᵁ U)).hom s)) := by
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  letI : Nonempty V := dominant_preimage_nonempty f hmap U
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
  letI : Nonempty ((normalizeMap C) ⁻¹ᵁ V) :=
    normalizeMap_preimage_nonempty C V
  letI : Nonempty ((normalizeMap B) ⁻¹ᵁ U) :=
    normalizeMap_preimage_nonempty B U
  letI : Algebra Γ(B, U) Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U) :=
    ((normalizeMap B).app U).hom.toAlgebra
  letI : Algebra Γ(C, V) Γ(normalizeScheme C, (normalizeMap C) ⁻¹ᵁ V) :=
    ((normalizeMap C).app V).hom.toAlgebra
  calc
    (normalizeFunctionFieldEquiv_of_affineOpen C V hV)
        (((normalizeScheme C).germToFunctionField ((normalizeMap C) ⁻¹ᵁ V)).hom
          (dominantNormalizationActualChartMap f hmap U hU s)) =
      ((normalizationChartIntegralClosureEquiv C V hV
        (dominantNormalizationActualChartMap f hmap U hU s) :
          integralClosure Γ(C, V) C.functionField) : C.functionField) :=
            (normalizationChartIntegralClosureEquiv_coe_eq_genericGerm C V hV _).symm
    _ = dominantFunctionFieldHom f hmap
      ((normalizationChartIntegralClosureEquiv B U hU s :
        integralClosure Γ(B, U) B.functionField) : B.functionField) :=
          dominantNormalizationActualChartMap_generic f hmap U hU s
    _ = dominantFunctionFieldHom f hmap
        ((normalizeFunctionFieldEquiv_of_affineOpen B U hU)
          (((normalizeScheme B).germToFunctionField ((normalizeMap B) ⁻¹ᵁ U)).hom s)) := by
            rw [normalizationChartIntegralClosureEquiv_coe_eq_genericGerm B U hU s]

end Negativity
