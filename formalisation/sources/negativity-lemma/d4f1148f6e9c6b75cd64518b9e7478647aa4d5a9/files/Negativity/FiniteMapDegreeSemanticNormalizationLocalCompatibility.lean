import Negativity.FiniteMapDegreeSemanticNormalizationLocalFamily
import Negativity.FiniteMapDegreeSemanticNormalizationPullbackTransition

/-! The actual local normalization lifts satisfy the transition condition of
the directed affine pullback cover, including its empty affine chart. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem dominantNormalizationLocalFamily_compatible
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B)
    {U V : B.affineOpens} (i : U ⟶ V) :
    Scheme.Cover.trans (B.directedAffineCover.pullback₁ (normalizeMap C ≫ f)) i ≫
      dominantNormalizationLocalFamily f hmap V =
    dominantNormalizationLocalFamily f hmap U := by
  classical
  by_cases hU : Nonempty U.1
  · have hV : Nonempty V.1 := by
      obtain ⟨x⟩ := hU
      exact ⟨⟨x.1, i.le x.2⟩⟩
    letI : Nonempty U.1 := hU
    letI : Nonempty V.1 := hV
    simp only [dominantNormalizationLocalFamily, dif_pos hU, dif_pos hV]
    apply (cancel_epi (pullbackRestrictIsoRestrict (normalizeMap C ≫ f) U.1).inv).mp
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have htr := directedAffinePullbackTransition_restrict (normalizeMap C ≫ f) i
    calc
      _ = (normalizeScheme C).homOfLE ((normalizeMap C ≫ f).preimage_mono i.le) ≫
          dominantNormalizationChartSchemeMap f hmap V.1 V.2 := by
            simpa only [Category.assoc] using
              congrArg (fun q => q ≫ dominantNormalizationChartSchemeMap f hmap V.1 V.2) htr
      _ = dominantNormalizationChartSchemeMap f hmap U.1 U.2 := by
            simpa only [Scheme.Hom.comp_preimage] using
              dominantNormalizationChartSchemeMap_transition f hmap i.le U.2 V.2
  · haveI : IsEmpty ((B.directedAffineCover.pullback₁ (normalizeMap C ≫ f)).X U) :=
      ⟨fun x => hU ⟨(B.directedAffineCover.pullbackHom (normalizeMap C ≫ f) U) x⟩⟩
    exact isInitialOfIsEmpty.hom_ext _ _

end Negativity
