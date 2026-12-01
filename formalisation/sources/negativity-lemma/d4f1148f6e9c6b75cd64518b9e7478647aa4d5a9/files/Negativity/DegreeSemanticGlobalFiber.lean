import Negativity.DegreeSemanticRationalOrderFiberAll
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! The affine normalization fiber used by local length calculations is
equivalent to the intrinsic scheme-theoretic point fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

def normalizationAffineFiberEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (x : U) :
    {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} ≃
      {y : normalizeScheme C // (normalizeMap C) y = x.1} where
  toFun y := ⟨y.1.1, y.2⟩
  invFun y := ⟨⟨y.1, by
    change (normalizeMap C) y.1 ∈ U
    rw [y.2]
    exact x.2⟩, y.2⟩
  left_inv y := by cases y; rfl
  right_inv y := by cases y; rfl

theorem normalizedCurve_globalFiber_finite
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (x : C) : Finite {y : normalizeScheme C // (normalizeMap C) y = x} := by
  letI : IsFinite (normalizeMap C) :=
    normalizeMap_isFinite_of_proper_curve k C sC hC
  have hfin : ((normalizeMap C) ⁻¹' {x}).Finite :=
    (normalizeMap C).finite_preimage_singleton x
  exact hfin.to_subtype

end Negativity
