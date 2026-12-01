import Negativity.DegreeSemanticGeometricBranchIndex

/-! The prime of the quotient branch is the prime of the corresponding
actual normalization point, pulled back to the local integral closure. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem parameterQuotientPrime_comap_eq_normalizationBranch
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) {t : C.presheaf.stalk x.1}
    (ht : t ≠ 0) (htmax : t ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk x.1))
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
    let A := Γ(C, U)
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B := integralClosure R K
    letI : Algebra A R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower A R K := functionField_isScalarTower C U x
    let p := (parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax).symm y
    PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {(algebraMap R B) t})) p =
      ((normalizationLocalBranchesEquiv C U hU x).symm y).1 := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure R K
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
  let p := (parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax).symm y
  let e₁ := parameterBranchEquivOverClosed R B ht htmax
  let e₂ : {q : PrimeSpectrum B //
      (PrimeSpectrum.comap (algebraMap R B) q).asIdeal =
        IsLocalRing.maximalIdeal R} ≃
      {q : PrimeSpectrum B //
        PrimeSpectrum.comap (algebraMap R B) q = IsLocalRing.closedPoint R} :=
    Equiv.subtypeEquivRight (fun q => by
      constructor
      · intro h
        exact PrimeSpectrum.ext h
      · intro h
        exact congrArg PrimeSpectrum.asIdeal h)
  have heq : (e₂ (e₁ p)) =
      (normalizationLocalBranchesEquiv C U hU x).symm y := by
    change e₂ (e₁ (((e₁.trans e₂).trans
      (normalizationLocalBranchesEquiv C U hU x)).symm y)) = _
    have h := (e₁.trans e₂).apply_symm_apply
      ((normalizationLocalBranchesEquiv C U hU x).symm y)
    simpa only [Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply] using h
  have hprime : (e₁ p).1 =
      PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {(algebraMap R B) t})) p := by
    rfl
  exact hprime.symm.trans (congrArg Subtype.val heq)

end Negativity
