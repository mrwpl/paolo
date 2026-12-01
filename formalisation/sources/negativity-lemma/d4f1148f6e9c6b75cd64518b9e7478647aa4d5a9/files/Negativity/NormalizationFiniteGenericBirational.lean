import Negativity.NormalizationFiniteGenericGerm
import Negativity.NormalizationFiniteFieldSectionCompatibility

/-! The actual map of function fields induced by normalization is inverse to
the fraction-field equivalence constructed from an affine normalization chart. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- The chart-level field equivalence is a left inverse to the actual map on
generic stalks of the normalization morphism. -/
theorem normalizeFunctionFieldEquiv_comp_stalkMap
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    (normalizeFunctionFieldEquiv_of_affineOpen C U hU).toRingHom.comp
      (normalizeFunctionFieldHom C) = RingHom.id C.functionField := by
  let N := normalizeScheme C
  let f := normalizeMap C
  letI : IsIntegral N := normalizeScheme_isIntegral C
  letI : Nonempty (f ⁻¹ᵁ U) := normalizeMap_preimage_nonempty C U
  letI : IsFractionRing Γ(C, U) C.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen C U hU
  apply IsFractionRing.ringHom_ext (A := Γ(C, U))
  intro a
  change (normalizeFunctionFieldEquiv_of_affineOpen C U hU)
      ((normalizeFunctionFieldHom C) ((C.germToFunctionField U).hom a)) =
    (C.germToFunctionField U).hom a
  rw [normalizeFunctionFieldHom_apply_germ C U a]
  exact normalizeFunctionFieldEquiv_apply_pulledSection C U hU a

/-- The function-field map induced by normalization is exactly the inverse
of the field equivalence obtained from any nonempty affine chart. -/
theorem normalizeFunctionFieldHom_eq_equiv_symm
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    normalizeFunctionFieldHom C =
      (normalizeFunctionFieldEquiv_of_affineOpen C U hU).symm.toRingHom := by
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  let e := normalizeFunctionFieldEquiv_of_affineOpen C U hU
  apply RingHom.ext
  intro x
  apply e.injective
  have h := congrArg (fun g : C.functionField →+* C.functionField => g x)
    (normalizeFunctionFieldEquiv_comp_stalkMap C U hU)
  simpa [e] using h

/-- Normalization induces a bijection on generic function fields. -/
theorem normalizeFunctionFieldHom_bijective
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    Function.Bijective (normalizeFunctionFieldHom C) := by
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  rw [normalizeFunctionFieldHom_eq_equiv_symm C U hU]
  exact (normalizeFunctionFieldEquiv_of_affineOpen C U hU).symm.bijective

end Negativity
