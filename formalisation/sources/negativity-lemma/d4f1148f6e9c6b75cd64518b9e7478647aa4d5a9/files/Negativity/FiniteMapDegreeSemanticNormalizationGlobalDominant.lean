import Negativity.FiniteMapDegreeSemanticNormalizationGlobalChart
import Negativity.FiniteMapDegreeSemanticNormalizationChartDominant

/-! The globally glued normalization lift is dominant, as witnessed on one
nonempty affine chart. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationLift_genericPoint
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B) :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
    (dominantNormalizationLift f hmap).base
      (genericPoint (normalizeScheme C)) = genericPoint (normalizeScheme B) := by
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
  obtain ⟨_, ⟨U : B.Opens, hU, rfl⟩, hxU, -⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint B)) isOpen_univ
  letI : Nonempty U := ⟨⟨genericPoint B, hxU⟩⟩
  let V := f ⁻¹ᵁ U
  let W := (normalizeMap C) ⁻¹ᵁ V
  letI : Nonempty V := dominant_preimage_nonempty f hmap U
  letI : Nonempty W := normalizeMap_preimage_nonempty C V
  letI : Nonempty ((normalizeMap B) ⁻¹ᵁ U) :=
    normalizeMap_preimage_nonempty B U
  have hchart := dominantNormalizationChartSchemeMap_genericPoint f hmap U hU
  have hlocal := dominantNormalizationLift_affineChart f hmap U hU
  have hη : W.ι (genericPoint (↑W : Scheme)) =
      genericPoint (normalizeScheme C) :=
    genericPoint_eq_of_isOpenImmersion W.ι
  calc
    (dominantNormalizationLift f hmap).base (genericPoint (normalizeScheme C)) =
        (dominantNormalizationLift f hmap).base
          (W.ι (genericPoint (↑W : Scheme))) := by rw [hη]
    _ = (dominantNormalizationChartSchemeMap f hmap U hU).base
          (genericPoint (↑W : Scheme)) := by
            simpa only [Scheme.Hom.comp_apply] using
              congrArg (fun q : (↑W : Scheme) ⟶ normalizeScheme B =>
                q.base (genericPoint (↑W : Scheme))) hlocal
    _ = genericPoint (normalizeScheme B) := hchart

end Negativity
