import Negativity.FiniteMapDegreeSemanticNormalizationChartGerm
import Negativity.NormalCurveValuation

/-! Restriction compatibility for the normalized affine chart maps. It is
checked in the actual function fields using generic-germ injectivity. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationActualChartMap_restrict
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint B)
    {W U : B.Opens} (hWU : W ≤ U)
    (hW : IsAffineOpen W) (hU : IsAffineOpen U)
    [Nonempty W] [Nonempty U]
    (s : Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U)) :
    let BW := (normalizeMap B) ⁻¹ᵁ W
    let BU := (normalizeMap B) ⁻¹ᵁ U
    let CW := (normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ W)
    let CU := (normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)
    let hBW : BW ≤ BU := (normalizeMap B).preimage_mono hWU
    let hCW : CW ≤ CU := (normalizeMap C).preimage_mono (f.preimage_mono hWU)
    ((normalizeScheme C).presheaf.map (homOfLE hCW).op).hom
      (dominantNormalizationActualChartMap f hmap U hU s) =
    dominantNormalizationActualChartMap f hmap W hW
      (((normalizeScheme B).presheaf.map (homOfLE hBW).op).hom s) := by
  let BW := (normalizeMap B) ⁻¹ᵁ W
  let BU := (normalizeMap B) ⁻¹ᵁ U
  let CW := (normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ W)
  let CU := (normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)
  let hBW : BW ≤ BU := (normalizeMap B).preimage_mono hWU
  let hCW : CW ≤ CU := (normalizeMap C).preimage_mono (f.preimage_mono hWU)
  let VW := f ⁻¹ᵁ W
  let VU := f ⁻¹ᵁ U
  let hVW : IsAffineOpen VW := hW.preimage f
  let hVU : IsAffineOpen VU := hU.preimage f
  letI : Nonempty VW := dominant_preimage_nonempty f hmap W
  letI : Nonempty VU := dominant_preimage_nonempty f hmap U
  letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : Nonempty BW := normalizeMap_preimage_nonempty B W
  letI : Nonempty BU := normalizeMap_preimage_nonempty B U
  letI : Nonempty CW := normalizeMap_preimage_nonempty C VW
  letI : Nonempty CU := normalizeMap_preimage_nonempty C VU
  apply (normalizeScheme C).germToFunctionField_injective CW
  apply (normalizeFunctionFieldEquiv_of_affineOpen C VW hVW).injective
  have hleft := germToFunctionField_restrict (normalizeScheme C) hCW
    (dominantNormalizationActualChartMap f hmap U hU s)
  have hright := germToFunctionField_restrict (normalizeScheme B) hBW s
  -- Both sides become the same image under the genuine field embedding.
  rw [hleft, normalizeFunctionFieldEquiv_affine_choice C VW VU hVW hVU]
  rw [dominantNormalizationActualChartMap_genericGerm f hmap U hU s]
  rw [← normalizeFunctionFieldEquiv_affine_choice B W U hW hU]
  rw [← hright]
  rw [← dominantNormalizationActualChartMap_genericGerm f hmap W hW
    (((normalizeScheme B).presheaf.map (homOfLE hBW).op).hom s)]
  rw [normalizeFunctionFieldEquiv_affine_choice C VW VU hVW hVU]

end Negativity
