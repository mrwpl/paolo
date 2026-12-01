import Negativity.CurveNormalization
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Properties available for the intrinsic normalization of an integral
curve. Finiteness of normalization over an arbitrary field remains a
separate theorem, not an assumption in the target. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem normalizeScheme_isIntegral
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C] :
    IsIntegral (normalizeScheme C) := by
  unfold normalizeScheme
  infer_instance

theorem normalizeMap_isIntegralHom
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C] :
    IsIntegralHom (normalizeMap C) := by
  change IsIntegralHom (genericToScheme C).fromNormalization
  infer_instance

theorem normalizeMap_isProper_of_finite
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    [IsFinite (normalizeMap C)] : IsProper (normalizeMap C) := by
  infer_instance

theorem normalizeStructure_isProper_of_finite
    {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    [IsFinite (normalizeMap C)] :
    IsProper (normalizeMap C ≫ sC) := by
  letI : IsProper (normalizeMap C) := normalizeMap_isProper_of_finite C
  infer_instance

theorem normalizeScheme_isNoetherian_of_finite
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    [IsFinite (normalizeMap C)] :
    IsNoetherian (normalizeScheme C) := by
  letI : IsLocallyNoetherian (normalizeScheme C) :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizeMap C)
  letI : CompactSpace (normalizeScheme C) :=
    QuasiCompact.compactSpace_of_compactSpace (normalizeMap C)
  exact ⟨⟩

end Negativity
