import Negativity.FiniteMapDegreeSemanticNormalizationGlobalLocal

/-! The global normalization lift is a morphism over the original finite map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem dominantNormalizationLift_overBase
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B) :
    dominantNormalizationLift f hmap ≫ normalizeMap B = normalizeMap C ≫ f := by
  apply Scheme.Cover.hom_ext
    (B.directedAffineCover.pullback₁ (normalizeMap C ≫ f))
  intro U
  rw [← Category.assoc]
  rw [dominantNormalizationLift_local]
  classical
  by_cases hU : Nonempty U.1
  · letI : Nonempty U.1 := hU
    simp only [dominantNormalizationLocalFamily, dif_pos hU, Category.assoc]
    rw [dominantNormalizationChartSchemeMap_overBase]
    rw [← Category.assoc]
    have hι : (pullbackRestrictIsoRestrict (normalizeMap C ≫ f) U.1).hom ≫
        ((normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U.1)).ι =
        (B.directedAffineCover.pullback₁ (normalizeMap C ≫ f)).f U := by
      change _ = CategoryTheory.Limits.pullback.fst (normalizeMap C ≫ f) U.1.ι
      simpa only [Scheme.Hom.comp_preimage] using
        pullbackRestrictIsoRestrict_hom_ι (normalizeMap C ≫ f) U.1
    rw [hι]
  · haveI : IsEmpty ((B.directedAffineCover.pullback₁ (normalizeMap C ≫ f)).X U) :=
      ⟨fun x => hU ⟨(B.directedAffineCover.pullbackHom (normalizeMap C ≫ f) U) x⟩⟩
    exact isInitialOfIsEmpty.hom_ext _ _

end Negativity
