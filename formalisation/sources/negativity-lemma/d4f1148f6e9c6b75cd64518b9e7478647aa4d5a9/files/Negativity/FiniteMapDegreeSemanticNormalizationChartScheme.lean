import Negativity.FiniteMapDegreeSemanticNormalizationChartBase
import Negativity.NormalizationFiniteScheme

/-! The local normalization-ring map as a genuine scheme morphism from
the normalized source chart into the normalized target scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

def dominantNormalizationChartSchemeMap
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    (↑((normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)) : Scheme) ⟶ normalizeScheme B := by
  let V := f ⁻¹ᵁ U
  let WC := (normalizeMap C) ⁻¹ᵁ V
  let WB := (normalizeMap B) ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  let hWC : IsAffineOpen WC := hV.preimage (normalizeMap C)
  let hWB : IsAffineOpen WB := hU.preimage (normalizeMap B)
  let φ := dominantNormalizationActualChartMap f hmap U hU
  exact hWC.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hWB.fromSpec

end Negativity
