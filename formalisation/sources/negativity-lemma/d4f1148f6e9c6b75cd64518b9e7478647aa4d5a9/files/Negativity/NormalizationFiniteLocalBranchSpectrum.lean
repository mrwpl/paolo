import Negativity.NormalizationFiniteLocalClosureMap

/-! Prime branches of the normalized local ring are precisely affine-chart
normalization primes that avoid the chart denominators. -/

noncomputable section

namespace Negativity

universe u v w

/-- Prime-spectrum localization equivalence for the canonical map between
the affine integral closure and the integral closure of a local chart ring. -/
def integralClosureLocalPrimeEquiv
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K]
    (M : Submonoid A) [IsLocalization M R] :
    let B := integralClosure A K
    let B' := integralClosure R K
    {p : PrimeSpectrum B //
      Disjoint (Algebra.algebraMapSubmonoid B M : Set B) p.asIdeal} ≃
      PrimeSpectrum B' := by
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra B B' :=
    (integralClosureMapAfterLocalization A R K).toAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid B M) B' :=
    integralClosureMapAfterLocalization_isLocalization A R K M
  exact (IsLocalization.primeSpectrumOrderIso
    (Algebra.algebraMapSubmonoid B M) B').symm.toEquiv

end Negativity
