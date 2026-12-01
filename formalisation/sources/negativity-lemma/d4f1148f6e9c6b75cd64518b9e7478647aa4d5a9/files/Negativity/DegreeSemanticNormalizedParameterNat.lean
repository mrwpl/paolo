import Negativity.DegreeSemanticNormalizedWeightFinite
import Mathlib.Data.ENat.BigOperators

/-! The singular local normalization identity as an equality of actual
natural-number composition lengths. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem proper_curve_parameter_length_toNat_eq_normalizedFiberSum
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) {t : C.presheaf.stalk x.1} (ht : t ≠ 0) :
    let R := C.presheaf.stalk x.1
    letI : Finite {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
      normalizedCurveFiber_finite k C sC hC U x
    letI : Fintype {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
      Fintype.ofFinite _
    (Module.length R (R ⧸ Ideal.span {t})).toNat =
      ∑ y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1},
        (normalizedParameterWeightedLength C U x y t).toNat := by
  let R := C.presheaf.stalk x.1
  letI : Finite {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
    normalizedCurveFiber_finite k C sC hC U x
  letI : Fintype {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
    Fintype.ofFinite _
  have hsum := proper_curve_parameter_length_eq_normalizedFiberSum_of_ne_zero
    k C sC hC U hU x ht
  dsimp only at hsum ⊢
  have hfin (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
      normalizedParameterWeightedLength C U x y t ≠ ⊤ :=
    normalizedParameterWeightedLength_ne_top k C sC hC U hU x y ht
  have h := congrArg ENat.toNat hsum
  rw [ENat.toNat_sum (fun y _ => hfin y)] at h
  exact h

end Negativity
