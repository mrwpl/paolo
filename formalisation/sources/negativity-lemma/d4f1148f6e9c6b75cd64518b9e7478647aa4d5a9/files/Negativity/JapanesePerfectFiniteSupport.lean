import Negativity.JapaneseFiniteConstants
import Negativity.JapaneseRationalCoefficientSupport

/-! A finite family of rational functions over the perfect closure uses
only a finite extension of the original coefficient field. -/

noncomputable section

namespace Negativity

universe u

/-- For any finite family of rational functions over `k^perf`, there is a
finite intermediate field `k'/k` containing all coefficients of chosen
numerator and denominator presentations. -/
theorem exists_finite_constant_field_for_rational_finset
    (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Finset (FractionRing (Polynomial (PerfectClosure k p)))) :
    letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
    ∃ k' : IntermediateField k (PerfectClosure k p),
      FiniteDimensional k k' ∧
      ∀ x ∈ s, ∃ P Q : Polynomial (PerfectClosure k p),
        algebraMap (Polynomial (PerfectClosure k p))
          (FractionRing (Polynomial (PerfectClosure k p))) Q ≠ 0 ∧
        x = algebraMap (Polynomial (PerfectClosure k p))
          (FractionRing (Polynomial (PerfectClosure k p))) P /
          algebraMap (Polynomial (PerfectClosure k p))
            (FractionRing (Polynomial (PerfectClosure k p))) Q ∧
        (∀ i, P.coeff i ∈ k') ∧ (∀ i, Q.coeff i ∈ k') := by
  letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
  let t := rationalCoefficientSupportFinset (PerfectClosure k p) s
  let k' := IntermediateField.adjoin k (t : Set (PerfectClosure k p))
  refine ⟨k', finiteDimensional_perfectClosure_adjoin_finset k p t, ?_⟩
  intro x hx
  exact rationalFunction_num_den_coeff_mem_adjoin k (PerfectClosure k p) s x hx

end Negativity
