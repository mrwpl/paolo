import Negativity.NormalizationFiniteFiberAffineClosure
import Negativity.NormalizationFiniteLocalBranchFiberFlat

/-! The algebraic local normalization branch primes are exactly the points of
the intrinsic normalized scheme lying over a point of an integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- Points of the intrinsic normalization above a curve point are the primes
of the integral closure of the actual local ring inside the actual function
field, lying over the closed point. -/
def normalizationLocalBranchesEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) :
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B := integralClosure R K
    let f := normalizeMap C
    let V := f ⁻¹ᵁ U
    {q : PrimeSpectrum B //
      PrimeSpectrum.comap (algebraMap R B) q = IsLocalRing.closedPoint R} ≃
      {y : V // f y.1 = x.1} := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let pA := hU.primeIdealOf x
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R pA.asIdeal := hU.isLocalization_stalk x
  letI : IsScalarTower A R K := AlgebraicGeometry.functionField_isScalarTower C U x
  let eLocal := integralClosureLocalPrimeFiberEquivFlat A R K pA
  let eGeo := normalizationFiberAffineClosureEquiv C U hU x
  exact eLocal.trans eGeo.symm

end Negativity
