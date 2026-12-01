import Negativity.NormalizationFiniteSectionCompatibility

/-! A nonempty open of an integral scheme has nonempty preimage under its
intrinsic normalization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem normalizeMap_preimage_nonempty
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) [Nonempty U] :
    Nonempty ((normalizeMap C) ⁻¹ᵁ U) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  letI : Surjective (normalizeMap C) := normalizeMap_surjective C
  obtain ⟨y, hy⟩ := (normalizeMap C).surjective x.1
  refine ⟨⟨y, ?_⟩⟩
  change normalizeMap C y ∈ U
  rw [hy]
  exact x.2

end Negativity
