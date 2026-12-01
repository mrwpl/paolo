import Negativity.FiniteMapDegreeSemanticNormalizationChartScheme
import Negativity.FiniteMapDegreeSemanticNormalizationChartInjective
import Mathlib.AlgebraicGeometry.FunctionField

/-! Injective maps of integral affine section rings send the generic point
to the generic point. This certifies dominance of local normalization lifts. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem specMap_genericPoint_of_injective
    (R S : CommRingCat.{u}) [IsDomain R] [IsDomain S]
    (φ : R ⟶ S) (hφ : Function.Injective φ.hom) :
    (Spec.map φ).base (genericPoint (Spec S)) = genericPoint (Spec R) := by
  rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change Ideal.comap φ.hom ⊥ = ⊥
  exact Ideal.comap_bot_of_injective φ.hom hφ

theorem dominantNormalizationChartSchemeMap_genericPoint
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    [IsFinite (normalizeMap C)] [IsFinite (normalizeMap B)]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
    letI : Nonempty (f ⁻¹ᵁ U) := dominant_preimage_nonempty f hmap U
    letI : Nonempty ((normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)) :=
      normalizeMap_preimage_nonempty C (f ⁻¹ᵁ U)
    letI : Nonempty ((normalizeMap B) ⁻¹ᵁ U) :=
      normalizeMap_preimage_nonempty B U
    (dominantNormalizationChartSchemeMap f hmap U hU).base
      (genericPoint (↑((normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)) : Scheme)) =
      genericPoint (normalizeScheme B) := by
  let V := f ⁻¹ᵁ U
  let WC := (normalizeMap C) ⁻¹ᵁ V
  let WB := (normalizeMap B) ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  let hWC : IsAffineOpen WC := hV.preimage (normalizeMap C)
  let hWB : IsAffineOpen WB := hU.preimage (normalizeMap B)
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsIntegral (normalizeScheme B) := normalizeScheme_isIntegral B
  letI : Nonempty V := dominant_preimage_nonempty f hmap U
  letI : Nonempty WC := normalizeMap_preimage_nonempty C V
  letI : Nonempty WB := normalizeMap_preimage_nonempty B U
  let φ := dominantNormalizationActualChartMap f hmap U hU
  letI : IsDomain Γ(normalizeScheme C, WC) :=
    IsIntegral.component_integral WC
  letI : IsDomain Γ(normalizeScheme B, WB) :=
    IsIntegral.component_integral WB
  have hφ : Function.Injective φ :=
    dominantNormalizationActualChartMap_injective f hmap U hU
  change (hWC.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hWB.fromSpec).base
      (genericPoint (↑WC : Scheme)) = genericPoint (normalizeScheme B)
  simp only [Scheme.Hom.comp_apply]
  rw [genericPoint_eq_of_isOpenImmersion hWC.isoSpec.hom]
  have hs := specMap_genericPoint_of_injective
    Γ(normalizeScheme B, WB) Γ(normalizeScheme C, WC)
    (CommRingCat.ofHom φ) hφ
  change hWB.fromSpec ((Spec.map (CommRingCat.ofHom φ)).base
    (genericPoint (Spec Γ(normalizeScheme C, WC)))) = genericPoint (normalizeScheme B)
  rw [hs]
  exact genericPoint_eq_of_isOpenImmersion hWB.fromSpec

end Negativity
