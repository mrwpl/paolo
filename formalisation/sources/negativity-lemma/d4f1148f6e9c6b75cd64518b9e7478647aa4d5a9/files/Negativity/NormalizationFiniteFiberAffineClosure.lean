import Negativity.NormalizationFiniteChartClosureEquiv
import Negativity.NormalizationFiniteFiberChart

/-! Intrinsic normalized curve fiber points correspond to primes of the
affine integral closure over the original affine point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- The actual geometric fiber of intrinsic normalization, seen in the
preimage of an affine chart, is the prime fiber of the chart's integral
closure in the curve function field. -/
def normalizationFiberAffineClosureEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) :
    let f := normalizeMap C
    let V := f ⁻¹ᵁ U
    let A := Γ(C, U)
    let B := integralClosure A C.functionField
    {y : V // f y.1 = x.1} ≃
      {q : PrimeSpectrum B //
        PrimeSpectrum.comap (algebraMap A B) q = hU.primeIdealOf x} := by
  let N := normalizeScheme C
  let f := normalizeMap C
  let V := f ⁻¹ᵁ U
  let A := Γ(C, U)
  let B := integralClosure A C.functionField
  letI : Algebra A Γ(N, V) := (f.app U).hom.toAlgebra
  let eB := normalizationChartIntegralClosureEquiv C U hU
  let eP : PrimeSpectrum Γ(N, V) ≃ PrimeSpectrum B :=
    (PrimeSpectrum.homeomorphOfRingEquiv eB.toRingEquiv).toEquiv
  have hmap : (eB.symm.toRingHom.comp (algebraMap A B)) =
      (algebraMap A Γ(N, V)) := by
    ext a
    exact eB.symm.commutes a
  let eFib :
      {q : PrimeSpectrum Γ(N, V) //
        PrimeSpectrum.comap (f.app U).hom q = hU.primeIdealOf x} ≃
      {q : PrimeSpectrum B //
        PrimeSpectrum.comap (algebraMap A B) q = hU.primeIdealOf x} := by
    apply Equiv.subtypeEquiv eP
    intro q
    have hcomp : PrimeSpectrum.comap (algebraMap A B) (eP q) =
        PrimeSpectrum.comap (f.app U).hom q := by
      change PrimeSpectrum.comap (algebraMap A B)
          (PrimeSpectrum.comap eB.symm.toRingHom q) =
        PrimeSpectrum.comap (f.app U).hom q
      rw [← PrimeSpectrum.comap_comp_apply, hmap]
      rfl
    rw [hcomp]
  exact (normalizationFiberChartEquiv C U hU x).trans eFib

end Negativity
