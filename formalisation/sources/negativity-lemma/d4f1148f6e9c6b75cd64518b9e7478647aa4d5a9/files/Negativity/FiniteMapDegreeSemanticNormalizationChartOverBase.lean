import Negativity.FiniteMapDegreeSemanticNormalizationChartScheme

/-! Each local normalization lift commutes with the original curve map
over the chosen affine target chart. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationChartSchemeMap_overBase
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    dominantNormalizationChartSchemeMap f hmap U hU ≫ normalizeMap B =
      ((normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)).ι ≫ normalizeMap C ≫ f := by
  let V := f ⁻¹ᵁ U
  let WC := (normalizeMap C) ⁻¹ᵁ V
  let WB := (normalizeMap B) ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  let hWC : IsAffineOpen WC := hV.preimage (normalizeMap C)
  let hWB : IsAffineOpen WB := hU.preimage (normalizeMap B)
  let φ := dominantNormalizationActualChartMap f hmap U hU
  apply (cancel_epi hWC.isoSpec.inv).mp
  dsimp only [dominantNormalizationChartSchemeMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec (normalizeMap B) hU hWB le_rfl]
  change _ = hWC.fromSpec ≫ normalizeMap C ≫ f
  rw [← Category.assoc hWC.fromSpec (normalizeMap C) f]
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec (normalizeMap C) hV hWC le_rfl]
  rw [Category.assoc]
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  simpa only [Scheme.Hom.app_eq_appLE, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, RingHom.comp_apply] using
    (dominantNormalizationActualChartMap_base f hmap U hU a)

end Negativity
