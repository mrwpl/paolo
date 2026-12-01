import Negativity.NormalizationFiniteGenericField

/-! The actual map on generic stalks induced by intrinsic normalization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- The homomorphism of function fields induced by the intrinsic
normalization map at its generic point. -/
def normalizeFunctionFieldHom
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C] :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    C.functionField →+* (normalizeScheme C).functionField := by
  let N := normalizeScheme C
  let f := normalizeMap C
  letI : IsIntegral N := normalizeScheme_isIntegral C
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  have hgen : f (genericPoint N) = genericPoint C := dominant_map_genericPoint f
  let h : C.presheaf.stalk (f (genericPoint N)) →+*
      N.presheaf.stalk (genericPoint N) := (f.stalkMap (genericPoint N)).hom
  rw [hgen] at h
  exact h

end Negativity
