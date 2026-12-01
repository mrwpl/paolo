import Negativity.FiniteMapDegreeSemanticNormalizationGlobalLift

/-! The global normalization lift restricts to its actual local maps. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominantNormalizationLift_local
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.affineOpens) :
    (B.directedAffineCover.pullback₁ (normalizeMap C ≫ f)).f U ≫
      dominantNormalizationLift f hmap =
    dominantNormalizationLocalFamily f hmap U := by
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected
    (B.directedAffineCover.pullback₁ (normalizeMap C ≫ f))
    (dominantNormalizationLocalFamily f hmap)
    (fun {U V} i => dominantNormalizationLocalFamily_compatible f hmap i) U

end Negativity
