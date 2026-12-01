import Negativity.NormalizationFiniteBranchSupport

/-! The primes of a local nonzero parameter quotient are exactly the finite
birational algebra's primes above the original closed point. -/

noncomputable section

namespace Negativity

universe u v

/-- For a nonzero nonunit parameter in a one-dimensional local domain,
vanishing of the parameter on a branch is equivalent to lying over the closed
point. -/
theorem parameter_zeroLocus_iff_over_closed
    (R : Type u) (B : Type v)
    [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R] [IsLocalRing R]
    [CommRing B] [Algebra R B]
    {t : R} (ht : t ≠ 0) (htmax : t ∈ IsLocalRing.maximalIdeal R)
    (p : PrimeSpectrum B) :
    p ∈ PrimeSpectrum.zeroLocus (Ideal.span {(algebraMap R B) t}) ↔
      (PrimeSpectrum.comap (algebraMap R B) p).asIdeal =
        IsLocalRing.maximalIdeal R := by
  constructor
  · intro hp
    have htp : (algebraMap R B) t ∈ p.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus p _).mp hp
        (Ideal.subset_span (Set.mem_singleton _))
    let q := PrimeSpectrum.comap (algebraMap R B) p
    have htq : t ∈ q.asIdeal := htp
    have hqne : q.asIdeal ≠ ⊥ := by
      intro heq
      have : t ∈ (⊥ : Ideal R) := heq ▸ htq
      exact ht (by simpa using this)
    exact IsLocalRing.eq_maximalIdeal (q.isPrime.isMaximal_of_ne_bot hqne)
  · intro hp
    apply (PrimeSpectrum.mem_zeroLocus p _).mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    change t ∈ (PrimeSpectrum.comap (algebraMap R B) p).asIdeal
    rw [hp]
    exact htmax

/-- The Artinian parameter quotient indexes exactly the branches of `B`
above the closed point of `R`. -/
def parameterBranchEquivOverClosed
    (R : Type u) (B : Type v)
    [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R] [IsLocalRing R]
    [CommRing B] [Algebra R B]
    {t : R} (ht : t ≠ 0) (htmax : t ∈ IsLocalRing.maximalIdeal R) :
    PrimeSpectrum (B ⧸ Ideal.span {(algebraMap R B) t}) ≃
      {p : PrimeSpectrum B //
        (PrimeSpectrum.comap (algebraMap R B) p).asIdeal =
          IsLocalRing.maximalIdeal R} :=
  (Ideal.primeSpectrumQuotientOrderIsoZeroLocus
      (Ideal.span {(algebraMap R B) t})).toEquiv.trans
    (Equiv.subtypeEquivRight
      (parameter_zeroLocus_iff_over_closed R B ht htmax))

end Negativity
