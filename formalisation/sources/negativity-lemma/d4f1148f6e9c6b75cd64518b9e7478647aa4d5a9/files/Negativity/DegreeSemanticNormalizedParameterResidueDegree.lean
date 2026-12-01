import Negativity.DegreeSemanticResidueDegreeFiber
import Negativity.DegreeSemanticNormalizedUnit

/-! The local normalization summand expressed using Mathlib's geometric
residue degree rather than a separately chosen quotient-field module. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizedParameterWeightedLength_toNat_eq_length_mul_residueDegree
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    {t : C.presheaf.stalk x.1} (ht : t ≠ 0) :
    let R := C.presheaf.stalk x.1
    let N := (normalizeScheme C).presheaf.stalk y.1.1
    let f := normalizeMap C
    let ψ : R →+* N := by
      let g := (f.stalkMap y.1.1).hom
      rw [y.2] at g
      exact g
    (normalizedParameterWeightedLength C U x y t).toNat =
      (Module.length N (N ⧸ Ideal.span {ψ t})).toNat * f.residueDegree y.1.1 := by
  let R := C.presheaf.stalk x.1
  let N := (normalizeScheme C).presheaf.stalk y.1.1
  let f := normalizeMap C
  let ψ : R →+* N := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  by_cases htmax : t ∈ IsLocalRing.maximalIdeal R
  · have hfactor := normalizedParameterWeightedLength_toNat_eq_length_mul_residueFinrank
      k C sC hC U hU x y ht htmax
    have hres := normalizedCurve_residueFinrank_eq_residueDegree C U x y
    dsimp only at hfactor hres ⊢
    rw [hres] at hfactor
    exact hfactor
  · have hzero := normalizedParameterWeightedLength_eq_zero_of_unit C U x y htmax
    rw [hzero]
    have hunit : IsUnit t := not_not.mp htmax
    have hN : ψ t ∉ IsLocalRing.maximalIdeal N := by
      exact fun hmem => hmem (hunit.map ψ)
    dsimp only
    rw [unitParameter_quotient_length_zero N hN]
    simp

end Negativity
