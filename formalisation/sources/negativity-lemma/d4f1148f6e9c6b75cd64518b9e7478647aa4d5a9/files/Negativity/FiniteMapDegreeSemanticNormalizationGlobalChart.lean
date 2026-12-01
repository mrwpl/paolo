import Negativity.FiniteMapDegreeSemanticNormalizationGlobalLocal

/-! On an actual nonempty affine target chart, the global lift is exactly
the local morphism constructed from integral closure. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem dominantNormalizationLift_affineChart
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    ((normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)).ι ≫ dominantNormalizationLift f hmap =
      dominantNormalizationChartSchemeMap f hmap U hU := by
  let i : B.affineOpens := ⟨U, hU⟩
  have h := congrArg
    (fun q => (pullbackRestrictIsoRestrict (normalizeMap C ≫ f) U).inv ≫ q)
    (dominantNormalizationLift_local f hmap i)
  simp only [dominantNormalizationLocalFamily, dite_eq_left]
    at h
  change (pullbackRestrictIsoRestrict (normalizeMap C ≫ f) U).inv ≫
      CategoryTheory.Limits.pullback.fst (normalizeMap C ≫ f) U.ι ≫
        dominantNormalizationLift f hmap =
    (pullbackRestrictIsoRestrict (normalizeMap C ≫ f) U).inv ≫
      (pullbackRestrictIsoRestrict (normalizeMap C ≫ f) U).hom ≫
        dominantNormalizationChartSchemeMap f hmap U hU at h
  change ((normalizeMap C ≫ f) ⁻¹ᵁ U).ι ≫ dominantNormalizationLift f hmap =
    dominantNormalizationChartSchemeMap f hmap U hU
  simpa only [← Category.assoc, pullbackRestrictIsoRestrict_inv_fst,
    Iso.inv_hom_id, Category.id_comp] using h

end Negativity
