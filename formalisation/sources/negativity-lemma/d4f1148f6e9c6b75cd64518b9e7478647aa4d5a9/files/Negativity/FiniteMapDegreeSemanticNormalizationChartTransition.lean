import Negativity.FiniteMapDegreeSemanticNormalizationChartRestrict
import Negativity.FiniteMapDegreeSemanticNormalizationChartScheme

/-! Compatibility of the actual local normalization lifts along affine-chart inclusions. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationChartSchemeMap_transition
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B)
    {W U : B.Opens} (hWU : W ≤ U)
    (hW : IsAffineOpen W) (hU : IsAffineOpen U)
    [Nonempty W] [Nonempty U] :
    (normalizeScheme C).homOfLE
        ((normalizeMap C).preimage_mono (f.preimage_mono hWU)) ≫
      dominantNormalizationChartSchemeMap f hmap U hU =
    dominantNormalizationChartSchemeMap f hmap W hW := by
  let BW := (normalizeMap B) ⁻¹ᵁ W
  let BU := (normalizeMap B) ⁻¹ᵁ U
  let CW := (normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ W)
  let CU := (normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)
  let hBW : BW ≤ BU := (normalizeMap B).preimage_mono hWU
  let hCW : CW ≤ CU := (normalizeMap C).preimage_mono (f.preimage_mono hWU)
  let hBU : IsAffineOpen BU := hU.preimage (normalizeMap B)
  let hBWaff : IsAffineOpen BW := hW.preimage (normalizeMap B)
  let hCU : IsAffineOpen CU := (hU.preimage f).preimage (normalizeMap C)
  let hCWaff : IsAffineOpen CW := (hW.preimage f).preimage (normalizeMap C)
  change (normalizeScheme C).homOfLE hCW ≫ hCU.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (dominantNormalizationActualChartMap f hmap U hU)) ≫
        hBU.fromSpec =
    hCWaff.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (dominantNormalizationActualChartMap f hmap W hW)) ≫
        hBWaff.fromSpec
  rw [hCU.isoSpec_hom, hCWaff.isoSpec_hom]
  rw [← Category.assoc]
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map CW CU hCW]
  simp only [Category.assoc]
  rw [← Spec.map_comp_assoc]
  have hring := dominantNormalizationActualChartMap_restrict f hmap hWU hW hU
  -- Contravariance of `Spec` turns the ring restriction square into a scheme square.
  rw [show CommRingCat.ofHom (dominantNormalizationActualChartMap f hmap U hU) ≫
      (normalizeScheme C).presheaf.map (homOfLE hCW).op =
      (normalizeScheme B).presheaf.map (homOfLE hBW).op ≫
        CommRingCat.ofHom (dominantNormalizationActualChartMap f hmap W hW) from by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro s
        simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
          RingHom.comp_apply] using hring s]
  rw [Spec.map_comp_assoc]
  rw [hBU.map_fromSpec hBWaff (homOfLE hBW).op]

end Negativity
