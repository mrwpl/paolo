import Negativity.DegreeSemanticGeometricResidueDegree
import Negativity.NormalizationFiniteBranchFiber
import Negativity.CurveAffineDimension

/-! A nonzero local Cartier parameter vanishing at a curve point indexes
exactly the actual points of the intrinsic normalization above that point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

noncomputable def parameterQuotientPrimesEquivNormalizationFiber
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) {t : C.presheaf.stalk x.1}
    (ht : t ≠ 0) (htmax : t ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk x.1)) :
    let A := Γ(C, U)
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B := integralClosure R K
    letI : Algebra A R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower A R K := functionField_isScalarTower C U x
    PrimeSpectrum (B ⧸ Ideal.span {(algebraMap R B) t}) ≃
      {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure R K
  letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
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
  exact (e₁.trans e₂).trans (normalizationLocalBranchesEquiv C U hU x)

end Negativity
