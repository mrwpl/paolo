import Negativity.FiniteMapDegreeSemanticNormalizationLocalCompatibility

/-! The genuine morphism between intrinsic normalizations induced by a finite
dominant morphism of integral schemes. No separability or normality of the
original source and target is assumed. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def dominantNormalizationLift
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B) :
    normalizeScheme C ⟶ normalizeScheme B :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    (B.directedAffineCover.pullback₁ (normalizeMap C ≫ f))
    (dominantNormalizationLocalFamily f hmap)
    (fun {U V} i => dominantNormalizationLocalFamily_compatible f hmap i)

end Negativity
