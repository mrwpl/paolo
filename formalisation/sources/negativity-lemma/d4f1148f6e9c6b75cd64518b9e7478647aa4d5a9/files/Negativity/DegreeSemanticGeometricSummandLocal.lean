import Negativity.DegreeSemanticGeometricBranchSum
import Negativity.DegreeSemanticQuotientBranchLocalHom
import Negativity.DegreeSemanticQuotientPrincipalWeighted

set_option maxHeartbeats 1000000

/-! Each Artinian quotient branch's weighted length is the corresponding
local integral-closure branch's principal quotient length. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

private theorem weightedPrincipalLength_congr_prime
    (R : Type u) (B : Type u)
    [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
    (t : R) (p q : PrimeSpectrum B) (hpq : p = q)
    (hp : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)))
    (hq : IsLocalHom (algebraMap R (Localization.AtPrime q.asIdeal))) :
    letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) := hp
    letI : IsLocalHom (algebraMap R (Localization.AtPrime q.asIdeal)) := hq
    Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⧸ Ideal.span
        {(algebraMap R (Localization.AtPrime p.asIdeal)) t}) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) =
    Module.length (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime q.asIdeal ⧸ Ideal.span
        {(algebraMap R (Localization.AtPrime q.asIdeal)) t}) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal)) := by
  cases hpq
  rfl

theorem parameterQuotient_geometricBranch_weightedLength_eq_localBranch
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) {t : C.presheaf.stalk x.1}
    (ht : t ≠ 0) (htmax : t ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk x.1))
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
    let A := Γ(C, U)
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B := integralClosure R K
    letI : IsNoetherianRing R := proper_curve_stalk_noetherian k C sC x.1
    letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
    letI : Module.Finite R B :=
      proper_curve_stalk_integralClosure_finite k C sC hC x.1
    letI : Algebra A R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower A R K := functionField_isScalarTower C U x
    let Q := B ⧸ Ideal.span {(algebraMap R B) t}
    letI : IsArtinianRing Q := finiteSubalgebra_parameterQuotient_isArtinian B ht
    let p := (parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax).symm y
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) :=
      finiteArtinianAlgebra_localBranches p
    letI : IsLocalHom (algebraMap R (Localization.AtPrime q.1.asIdeal)) :=
      by
        change IsLocalHom ((algebraMap B _).comp (algebraMap R B))
        exact normalizationLocalBranch_stalkMap_isLocalHom C U hU x y
    Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) =
    Module.length (Localization.AtPrime q.1.asIdeal)
      (Localization.AtPrime q.1.asIdeal ⧸ Ideal.span
        {(algebraMap R (Localization.AtPrime q.1.asIdeal)) t}) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField (Localization.AtPrime q.1.asIdeal)) := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure R K
  letI : IsNoetherianRing R := proper_curve_stalk_noetherian k C sC x.1
  letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
  letI : Module.Finite R B :=
    proper_curve_stalk_integralClosure_finite k C sC hC x.1
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  let Q := B ⧸ Ideal.span {(algebraMap R B) t}
  letI : IsArtinianRing Q := finiteSubalgebra_parameterQuotient_isArtinian B ht
  let p := (parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax).symm y
  let q := (normalizationLocalBranchesEquiv C U hU x).symm y
  letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) :=
    finiteArtinianAlgebra_localBranches p
  have hprime := parameterQuotientPrime_comap_eq_normalizationBranch
    C hC U hU x ht htmax y
  have hS := parameterQuotientBranch_isLocalHom C hC U hU x ht htmax y
  dsimp only at hprime hS ⊢
  have h := quotientAtPrime_principalWeightedLength_eq_localQuotient
    R B t p (finiteArtinianAlgebra_localBranches p) hS
  dsimp only at h
  exact h.trans (weightedPrincipalLength_congr_prime R B t _ _ hprime hS
    (normalizationLocalBranch_stalkMap_isLocalHom C U hU x y))

end Negativity
