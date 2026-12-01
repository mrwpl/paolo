import Negativity.NormalizationFiniteStalkTransport
import Negativity.NormalizationFinitePreimageNonempty

/-! Compatibility of the actual generic-stalk map of normalization with
germs of regular functions on nonempty opens. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizeFunctionFieldHom_apply_germ
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) [Nonempty U] (a : Γ(C, U)) :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : Nonempty ((normalizeMap C) ⁻¹ᵁ U) :=
      normalizeMap_preimage_nonempty C U
    (normalizeFunctionFieldHom C) ((C.germToFunctionField U).hom a) =
      (((normalizeScheme C).germToFunctionField ((normalizeMap C) ⁻¹ᵁ U)).hom
        (((normalizeMap C).app U).hom a)) := by
  let N := normalizeScheme C
  let f := normalizeMap C
  letI : IsIntegral N := normalizeScheme_isIntegral C
  letI : Nonempty (f ⁻¹ᵁ U) := normalizeMap_preimage_nonempty C U
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  have hgen : f (genericPoint N) = genericPoint C := dominant_map_genericPoint f
  have hy : genericPoint C ∈ U :=
    ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty U))
  have h := germ_stalkMap_rewrite f (genericPoint N) (genericPoint C) hgen U hy a
  change (normalizeFunctionFieldHom C) ((C.germToFunctionField U).hom a) =
      ((N.germToFunctionField (f ⁻¹ᵁ U)).hom ((f.app U).hom a))
  simpa [normalizeFunctionFieldHom, Scheme.germToFunctionField] using h

end Negativity
