import Negativity.DegreeSemanticGeometricWeightedSum
import Negativity.DegreeSemanticGeometricFiberFinite
import Negativity.DegreeSemanticNormalizedUnit

/-! The singular local intersection formula for every nonzero local
Cartier parameter, including units. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem proper_curve_parameter_length_eq_normalizedFiberSum_of_ne_zero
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
    Module.length R (R ⧸ Ideal.span {t}) =
      ∑ y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1},
        normalizedParameterWeightedLength C U x y t := by
  let R := C.presheaf.stalk x.1
  letI : Finite {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
    normalizedCurveFiber_finite k C sC hC U x
  letI : Fintype {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
    Fintype.ofFinite _
  by_cases htmax : t ∈ IsLocalRing.maximalIdeal R
  · have h := proper_curve_parameter_length_eq_normalizedFiberSum
      k C sC hC U hU x ht htmax
    dsimp only at h ⊢
    convert h using 1
    apply Finset.sum_congr
    · ext y
      simp
    · intro y _
      rfl
  · change Module.length R (R ⧸ Ideal.span {t}) = _
    rw [unitParameter_quotient_length_zero R htmax]
    simp only [normalizedParameterWeightedLength_eq_zero_of_unit C U x _ htmax,
      Finset.sum_const_zero]

end Negativity
