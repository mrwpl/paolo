import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Finiteness.Ideal

/-! The generic-fibre commutative algebra in the manuscript.
The geometric failure of dominance must still supply the empty difference
on the actual generic fibre and finite generation of its radial ideal. -/

namespace RationalCurves.JetAlgebra

variable {R : Type*} [CommRing R] (I J : Ideal R)

theorem radical_of_no_escaping_prime
    (h : PrimeSpectrum.zeroLocus (I : Set R) \ PrimeSpectrum.zeroLocus (J : Set R) = ∅) :
    J ≤ I.radical :=
  (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff I J).mp (Set.sdiff_eq_empty.mp h)

theorem generic_power_containment (hJ : J.FG)
    (h : PrimeSpectrum.zeroLocus (I : Set R) \ PrimeSpectrum.zeroLocus (J : Set R) = ∅) :
    ∃ M : ℕ, 0 < M ∧ J^M ≤ I := by
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (radical_of_no_escaping_prime I J h) hJ
  exact ⟨n+1,by omega,(Ideal.pow_le_pow_right n.le_succ).trans hn⟩

theorem filtration_tail_le (p M i : ℕ) (hJM : J^M ≤ I) (hi : M ≤ i) :
    I^p * J^i ≤ I^(p+1) := by
  calc
    _ ≤ I^p * I := Ideal.mul_mono_right ((Ideal.pow_le_pow_right hi).trans hJM)
    _ = _ := (pow_succ I p).symm

theorem filtration_tail_eq (p M i : ℕ) (hJM : J^M ≤ I) (hi : M ≤ i) :
    I^p * J^i ⊔ I^(p+1) = I^p * J^(i+1) ⊔ I^(p+1) := by
  rw [sup_eq_right.mpr (filtration_tail_le I J p M i hJM hi),
      sup_eq_right.mpr (filtration_tail_le I J p M (i+1) hJM (hi.trans i.le_succ))]

end RationalCurves.JetAlgebra
