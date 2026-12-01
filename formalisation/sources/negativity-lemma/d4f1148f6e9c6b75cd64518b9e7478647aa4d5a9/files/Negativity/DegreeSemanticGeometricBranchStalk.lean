import Negativity.DegreeSemanticGeometricBranch
import Negativity.DegreeSemanticBranchLocalIso

/-! The stalk at an actual normalization point is the local ring of its
corresponding branch of the integral closure of the curve stalk. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

noncomputable def normalizationStalkLocalBranchEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B' := integralClosure R K
    letI : Algebra (Γ(C, U)) R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower (Γ(C, U)) R K := functionField_isScalarTower C U x
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    (normalizeScheme C).presheaf.stalk y.1.1 ≃+*
      Localization.AtPrime q.1.asIdeal := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  let q := (normalizationLocalBranchesEquiv C U hU x).symm y
  let f := normalizeMap C
  let V := f ⁻¹ᵁ U
  letI : IsAffineHom f := by
    change IsAffineHom ((genericToScheme C).fromNormalization)
    infer_instance
  let hV : IsAffineOpen V := hU.preimage f
  letI : Algebra A Γ(normalizeScheme C, V) := (f.app U).hom.toAlgebra
  let e := (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
  let J : Ideal B := (hV.primeIdealOf y.1).asIdeal.comap e.symm.toRingHom
  let φ := integralClosureMapAfterLocalization A R K
  letI : Algebra B B' := φ.toAlgebra
  have hPrime := normalizationLocalBranch_prime_compat C U hU x y
  have hJ : J = q.1.asIdeal.comap φ := by
    have h := congrArg PrimeSpectrum.asIdeal hPrime
    exact h.symm
  let eStalk : (normalizeScheme C).presheaf.stalk y.1.1 ≃+*
      Localization.AtPrime J := normalizationStalkAffineClosureEquiv C U hU y.1
  let eLocal : Localization.AtPrime J ≃+* Localization.AtPrime q.1.asIdeal := by
    have hM : J.primeCompl = (q.1.asIdeal.comap φ).primeCompl := by
      ext z
      change z ∉ J ↔ z ∉ q.1.asIdeal.comap φ
      rw [hJ]
    exact (RingEquiv.cast hM).trans
      (integralClosureLocalBranchIso A R K
        (hU.primeIdealOf x).asIdeal.primeCompl q.1)
  exact eStalk.trans eLocal

end Negativity
