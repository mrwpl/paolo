import Negativity.NormalizationFiniteScheme

/-! Properness and Noetherianity consequences of finite normalization of
proper integral curves over arbitrary fields. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The normalization of a proper integral curve is proper over the same
arbitrary base field. -/
theorem normalizeStructure_isProper_of_proper_curve
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    IsProper (normalizeMap C ≫ sC) := by
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  exact normalizeStructure_isProper_of_finite C sC

/-- The normalization of a proper integral curve is Noetherian. -/
theorem normalizeScheme_isNoetherian_of_proper_curve
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    IsNoetherian (normalizeScheme C) := by
  letI : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian sC
  letI : CompactSpace C :=
    QuasiCompact.compactSpace_of_compactSpace sC
  letI : IsNoetherian C := ⟨⟩
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  exact normalizeScheme_isNoetherian_of_finite C

end Negativity
