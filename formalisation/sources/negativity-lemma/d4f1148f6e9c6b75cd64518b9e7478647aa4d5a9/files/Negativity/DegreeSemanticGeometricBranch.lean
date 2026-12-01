import Negativity.DegreeSemanticNormalizationStalk
import Negativity.NormalizationFiniteLocalGeometricFiber

/-! Prime-index compatibility between the local integral-closure branch
equivalence and the actual geometric normalization fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationLocalBranch_prime_compat
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
    let A := Γ(C, U)
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B := integralClosure A K
    let B' := integralClosure R K
    let f := normalizeMap C
    let V := f ⁻¹ᵁ U
    letI : IsAffineHom f := by
      change IsAffineHom ((genericToScheme C).fromNormalization)
      infer_instance
    letI : Algebra A Γ(normalizeScheme C, V) := (f.app U).hom.toAlgebra
    letI : Algebra A R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower A R K := functionField_isScalarTower C U x
    letI : Algebra B B' :=
      (integralClosureMapAfterLocalization A R K).toAlgebra
    let e := (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
    let hV : IsAffineOpen V := hU.preimage f
    let qS := hV.primeIdealOf y.1
    let qR := (normalizationLocalBranchesEquiv C U hU x).symm y
    PrimeSpectrum.comap (integralClosureMapAfterLocalization A R K) qR.1 =
      PrimeSpectrum.comap e.symm.toRingHom qS := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  letI : Algebra B B' :=
    (integralClosureMapAfterLocalization A R K).toAlgebra
  let eLocal := integralClosureLocalPrimeFiberEquivFlat A R K (hU.primeIdealOf x)
  let eGeo := normalizationFiberAffineClosureEquiv C U hU x
  let qR := (normalizationLocalBranchesEquiv C U hU x).symm y
  have hE : eLocal qR = eGeo y := by
    exact eLocal.apply_symm_apply (eGeo y)
  have hleft : (eLocal qR).1 =
      PrimeSpectrum.comap (integralClosureMapAfterLocalization A R K) qR.1 := by
    rfl
  letI : IsAffineHom (normalizeMap C) := by
    change IsAffineHom ((genericToScheme C).fromNormalization)
    infer_instance
  let hV : IsAffineOpen (normalizeMap C ⁻¹ᵁ U) :=
    hU.preimage (normalizeMap C)
  letI : Algebra A Γ(normalizeScheme C, normalizeMap C ⁻¹ᵁ U) :=
    ((normalizeMap C).app U).hom.toAlgebra
  let e := (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
  have hright : (eGeo y).1 =
      PrimeSpectrum.comap e.symm.toRingHom (hV.primeIdealOf y.1) := by
    rfl
  exact hleft.symm.trans ((congrArg Subtype.val hE).trans hright)

end Negativity
