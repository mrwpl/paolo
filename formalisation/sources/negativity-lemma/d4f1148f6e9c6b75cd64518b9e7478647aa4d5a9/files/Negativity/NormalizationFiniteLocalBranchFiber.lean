import Negativity.NormalizationFiniteLocalBranchNaturality

/-! The local normalized prime fibers and affine normalized prime fibers have
the same contraction condition over the curve point. -/

noncomputable section

namespace Negativity

universe u v w

theorem integralClosureLocalPrime_over_closed_iff_over_base
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K]
    (pA : PrimeSpectrum A) [IsLocalization.AtPrime R pA.asIdeal]
    [IsLocalRing R]
    (q : PrimeSpectrum (integralClosure R K)) :
    let B := integralClosure A K
    let B' := integralClosure R K
    letI : Algebra B B' :=
      (integralClosureMapAfterLocalization A R K).toAlgebra
    PrimeSpectrum.comap (algebraMap R B') q = IsLocalRing.closedPoint R ↔
      PrimeSpectrum.comap (algebraMap A B)
        (PrimeSpectrum.comap (algebraMap B B') q) = pA := by
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra B B' :=
    (integralClosureMapAfterLocalization A R K).toAlgebra
  let M := pA.asIdeal.primeCompl
  have hsq := integralClosureLocalPrime_comap_square A R K q
  have hclosed :
      PrimeSpectrum.comap (algebraMap A R) (IsLocalRing.closedPoint R) = pA := by
    apply PrimeSpectrum.ext
    exact IsLocalization.AtPrime.under_maximalIdeal R pA.asIdeal
  constructor
  · intro h
    rw [hsq, h, hclosed]
  · intro h
    apply PrimeSpectrum.localization_comap_injective R M
    calc
      PrimeSpectrum.comap (algebraMap A R)
          (PrimeSpectrum.comap (algebraMap R B') q) =
          PrimeSpectrum.comap (algebraMap A B)
            (PrimeSpectrum.comap (algebraMap B B') q) := hsq.symm
      _ = pA := h
      _ = PrimeSpectrum.comap (algebraMap A R)
          (IsLocalRing.closedPoint R) := hclosed.symm

end Negativity
