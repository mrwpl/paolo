import Negativity.NormalizationFiniteLocalBranchFiber

/-! Restriction of the integral-closure localization spectrum equivalence to
the fiber over a local curve point. -/

noncomputable section

namespace Negativity

universe u v w

def integralClosureLocalPrimeFiberEquiv
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K]
    (pA : PrimeSpectrum A) [IsLocalization.AtPrime R pA.asIdeal]
    [IsLocalRing R] :
    let B := integralClosure A K
    let B' := integralClosure R K
    letI : Algebra B B' :=
      (integralClosureMapAfterLocalization A R K).toAlgebra
    {q : PrimeSpectrum B' //
      PrimeSpectrum.comap (algebraMap R B') q = IsLocalRing.closedPoint R} ≃
      {q : {p : PrimeSpectrum B //
        Disjoint (Algebra.algebraMapSubmonoid B pA.asIdeal.primeCompl : Set B) p.asIdeal} //
        PrimeSpectrum.comap (algebraMap A B) q.1 = pA} := by
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra B B' :=
    (integralClosureMapAfterLocalization A R K).toAlgebra
  let M := pA.asIdeal.primeCompl
  let e := (integralClosureLocalPrimeEquiv A R K M).symm
  apply Equiv.subtypeEquiv e
  intro q
  change PrimeSpectrum.comap (algebraMap R B') q = IsLocalRing.closedPoint R ↔
    PrimeSpectrum.comap (algebraMap A B)
      (PrimeSpectrum.comap (algebraMap B B') q) = pA
  exact integralClosureLocalPrime_over_closed_iff_over_base A R K pA q

end Negativity
