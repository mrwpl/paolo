import Negativity.FiniteMapDegreeSemanticNormalizationChartActual

/-! The actual chart map on normalizations commutes with the original
finite dominant map on the base affine section ring. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationActualChartMap_base
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (a : Γ(B, U)) :
    dominantNormalizationActualChartMap f hmap U hU
      (((normalizeMap B).app U).hom a) =
        ((normalizeMap C).app (f ⁻¹ᵁ U)).hom ((f.app U).hom a) := by
  letI : Nonempty (f ⁻¹ᵁ U) := dominant_preimage_nonempty f hmap U
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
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
  apply eC.injective
  dsimp only [dominantNormalizationActualChartMap, RingHom.comp_apply]
  change eC (eC.symm (g (eB (((normalizeMap B).app U).hom a)))) =
    eC (((normalizeMap C).app V).hom (((f.app U).hom) a))
  rw [eC.apply_symm_apply]
  apply Subtype.ext
  change (g (eB (algebraMap Γ(B, U)
      Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U) a)) : C.functionField) =
    (eC (algebraMap Γ(C, V)
      Γ(normalizeScheme C, (normalizeMap C) ⁻¹ᵁ V)
      ((algebraMap Γ(B, U) Γ(C, V)) a)) : C.functionField)
  rw [eB.commutes, g.commutes, eC.commutes]
  rfl

end Negativity
