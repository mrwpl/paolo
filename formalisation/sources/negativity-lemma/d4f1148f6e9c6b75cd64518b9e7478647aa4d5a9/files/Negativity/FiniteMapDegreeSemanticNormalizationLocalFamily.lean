import Negativity.FiniteMapDegreeSemanticNormalizationChartTransition
import Negativity.FiniteMapDegreeSemanticNormalizationChartOverBase

/-! Local maps on the pullback of the directed affine cover. The empty chart
has the unique map from an empty scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

def dominantNormalizationLocalFamily
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.affineOpens) :
    (B.directedAffineCover.pullback₁
      (normalizeMap C ≫ f)).X U ⟶ normalizeScheme B := by
  classical
  by_cases hU : Nonempty U.1
  · letI : Nonempty U.1 := hU
    exact (pullbackRestrictIsoRestrict (normalizeMap C ≫ f) U.1).hom ≫
      dominantNormalizationChartSchemeMap f hmap U.1 U.2
  · haveI : IsEmpty ((B.directedAffineCover.pullback₁
        (normalizeMap C ≫ f)).X U) :=
      ⟨fun x => hU ⟨((B.directedAffineCover).pullbackHom
        (normalizeMap C ≫ f) U) x⟩⟩
    exact isInitialOfIsEmpty.to _

end Negativity
