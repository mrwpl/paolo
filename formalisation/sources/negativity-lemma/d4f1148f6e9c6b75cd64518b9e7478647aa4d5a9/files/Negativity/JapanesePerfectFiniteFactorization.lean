import Negativity.JapanesePerfectFiniteSupport
import Negativity.JapaneseRationalFactorization

/-! Factoring finite families of rational functions over the perfect
closure through a finite constant subextension. -/

noncomputable section

namespace Negativity

universe u

/-- For every finite family of rational functions over `k^perf`, there is
a finite coefficient field `k'/k` through whose rational function field
all members of the family factor. -/
theorem exists_finite_constant_field_rational_factorization
    (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Finset (FractionRing (Polynomial (PerfectClosure k p)))) :
    letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
    ∃ k' : IntermediateField k (PerfectClosure k p),
      FiniteDimensional k k' ∧
      ∀ x ∈ s,
        x ∈ (rationalFunctionCoefficientMap k' (PerfectClosure k p)
          (algebraMap k' (PerfectClosure k p))).range := by
  letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
  obtain ⟨k', hfin, hcoeff⟩ := exists_finite_constant_field_for_rational_finset k p s
  refine ⟨k', hfin, ?_⟩
  intro x hx
  obtain ⟨P, Q, _, hpq, hP, hQ⟩ := hcoeff x hx
  apply rationalFunction_mem_coefficient_field_range k' (PerfectClosure k p) x P Q hpq
  · intro i
    exact ⟨⟨P.coeff i, hP i⟩, rfl⟩
  · intro i
    exact ⟨⟨Q.coeff i, hQ i⟩, rfl⟩

end Negativity
