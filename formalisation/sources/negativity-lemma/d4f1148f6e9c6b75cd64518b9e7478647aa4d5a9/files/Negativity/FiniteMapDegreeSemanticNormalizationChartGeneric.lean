import Negativity.FiniteMapDegreeSemanticNormalizationChartField

/-! Every actual normalization chart map is induced by the same genuine
embedding of generic function fields. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationActualChartMap_generic
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U)) :
    let V := f ⁻¹ᵁ U
    let hV : IsAffineOpen V := hU.preimage f
    letI : Nonempty V := dominant_preimage_nonempty f hmap U
    letI : Algebra Γ(B, U) Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U) :=
      ((normalizeMap B).app U).hom.toAlgebra
    letI : Algebra Γ(C, V) Γ(normalizeScheme C, (normalizeMap C) ⁻¹ᵁ V) :=
      ((normalizeMap C).app V).hom.toAlgebra
    ((normalizationChartIntegralClosureEquiv C V hV
      (dominantNormalizationActualChartMap f hmap U hU s) :
        integralClosure Γ(C, V) C.functionField) : C.functionField) =
      dominantFunctionFieldHom f hmap
        ((normalizationChartIntegralClosureEquiv B U hU s :
          integralClosure Γ(B, U) B.functionField) : B.functionField) := by
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  letI : Nonempty V := dominant_preimage_nonempty f hmap U
  letI : Algebra Γ(B, U) Γ(C, V) := (f.app U).hom.toAlgebra
  letI : Algebra Γ(B, U) B.functionField :=
    (B.germToFunctionField U).hom.toAlgebra
  letI : Algebra Γ(C, V) C.functionField :=
    (C.germToFunctionField V).hom.toAlgebra
  letI : Algebra Γ(B, U) C.functionField :=
    ((C.germToFunctionField V).hom.comp (f.app U).hom).toAlgebra
  letI : IsScalarTower Γ(B, U) Γ(C, V) C.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Γ(B, U) Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U) :=
    ((normalizeMap B).app U).hom.toAlgebra
  letI : Algebra Γ(C, V) Γ(normalizeScheme C, (normalizeMap C) ⁻¹ᵁ V) :=
    ((normalizeMap C).app V).hom.toAlgebra
  let eB := normalizationChartIntegralClosureEquiv B U hU
  let eC := normalizationChartIntegralClosureEquiv C V hV
  let g := dominantNormalizationChartMap f hmap U
  change ((eC (eC.symm (g (eB s))):
    integralClosure Γ(C, V) C.functionField) : C.functionField) =
      dominantFunctionFieldHom f hmap ((eB s :
        integralClosure Γ(B, U) B.functionField) : B.functionField)
  rw [eC.apply_symm_apply]
  exact integralClosureMapTowerTop_coe
    Γ(B, U) Γ(C, V) B.functionField C.functionField
    ({ dominantFunctionFieldHom f hmap with
      commutes' := fun r => dominantFunctionFieldHom_affine_apply f hmap U r })
    (eB s)

end Negativity
