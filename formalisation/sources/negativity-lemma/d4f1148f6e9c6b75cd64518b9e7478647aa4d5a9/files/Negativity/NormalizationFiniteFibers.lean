import Negativity.NormalizationFiniteScheme
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Finite local branch sets for intrinsic normalization of a proper integral
curve over an arbitrary field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Every point of a proper integral curve has only finitely many points of its
intrinsic normalization above it. This includes inseparable ground fields. -/
theorem normalizeMap_finite_preimage_singleton
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) (x : C) :
    Set.Finite ((normalizeMap C) ⁻¹' {x}) := by
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  exact (normalizeMap C).finite_preimage_singleton x

end Negativity
