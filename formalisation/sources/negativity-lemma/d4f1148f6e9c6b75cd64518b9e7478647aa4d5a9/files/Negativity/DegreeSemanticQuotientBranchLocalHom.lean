import Negativity.DegreeSemanticQuotientBranchPrime
import Negativity.DegreeSemanticGeometricLocalHom

/-! The local quotient branch is local over the original curve stalk. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem parameterQuotientBranch_isLocalHom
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
    IsLocalHom (algebraMap R (Localization.AtPrime
      (PrimeSpectrum.comap (Ideal.Quotient.mk
        (Ideal.span {(algebraMap R B) t})) p).asIdeal)) := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure R K
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  let p := (parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax).symm y
  have hprime := parameterQuotientPrime_comap_eq_normalizationBranch
    C hC U hU x ht htmax y
  dsimp only at hprime ⊢
  rw [hprime]
  change IsLocalHom ((algebraMap B _).comp (algebraMap R B))
  exact normalizationLocalBranch_stalkMap_isLocalHom C U hU x y

end Negativity
