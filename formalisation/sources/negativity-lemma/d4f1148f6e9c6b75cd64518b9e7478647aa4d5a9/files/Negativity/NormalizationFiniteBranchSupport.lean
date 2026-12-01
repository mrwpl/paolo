import Negativity.NormalizationFiniteCurveBranchSum

/-! Every branch in a nonzero local parameter quotient of a finite birational
algebra lies over the closed point of the original one-dimensional local ring. -/

noncomputable section

namespace Negativity

universe u v

/-- A prime of `B/tB` is supported over the unique closed point of the
one-dimensional local domain `R` whenever `t` is nonzero. -/
theorem parameter_branch_liesOver_maximal
    (R : Type u) (B : Type v)
    [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R] [IsLocalRing R]
    [CommRing B] [Algebra R B]
    {t : R} (ht : t ≠ 0)
    (p : PrimeSpectrum (B ⧸ Ideal.span {(algebraMap R B) t})) :
    (PrimeSpectrum.comap
      (algebraMap R (B ⧸ Ideal.span {(algebraMap R B) t})) p).asIdeal =
      IsLocalRing.maximalIdeal R := by
  let Q := B ⧸ Ideal.span {(algebraMap R B) t}
  let q := PrimeSpectrum.comap (algebraMap R Q) p
  have hzero : algebraMap R Q t = 0 := by
    change Ideal.Quotient.mk _ ((algebraMap R B) t) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
  have htq : t ∈ q.asIdeal := by
    change algebraMap R Q t ∈ p.asIdeal
    rw [hzero]
    exact p.asIdeal.zero_mem
  have hqne : q.asIdeal ≠ ⊥ := by
    intro heq
    have : t ∈ (⊥ : Ideal R) := heq ▸ htq
    exact ht (by simpa using this)
  exact IsLocalRing.eq_maximalIdeal (q.isPrime.isMaximal_of_ne_bot hqne)

end Negativity
