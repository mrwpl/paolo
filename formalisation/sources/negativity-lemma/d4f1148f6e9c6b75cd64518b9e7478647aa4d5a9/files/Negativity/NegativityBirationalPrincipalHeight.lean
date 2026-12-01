import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! A nonzero function vanishing at a point of a Noetherian integral affine
scheme has a height-one divisor component through that point. This is
the principal-ideal-theorem input for showing the strict transform of a
base function meets an exceptional fiber. -/

namespace Negativity

theorem exists_height_one_prime_between_principal_and_center
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (m : Ideal R) [m.IsPrime]
    (g : R) (hg0 : g ≠ 0) (hgm : g ∈ m) :
    ∃ p : Ideal R, p.IsPrime ∧ p.height = 1 ∧
      g ∈ p ∧ p ≤ m := by
  have hspan : Ideal.span {g} ≤ m :=
    Ideal.span_le.mpr (by simpa using hgm)
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le hspan
  haveI : p.IsPrime := hp.isPrime
  have hgle : Ideal.span {g} ≤ p := hp.le
  have hlow : (1 : ℕ∞) ≤ p.height := by
    have hnd : g ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_iff_ne_zero.mpr hg0
    have hnu : ¬ IsUnit g := by
      intro hu
      exact (inferInstance : m.IsPrime).ne_top
        (Ideal.eq_top_of_isUnit_mem m hgm hu)
    rw [← Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hnd hnu]
    exact Ideal.height_mono hgle
  have hupp : p.height ≤ (1 : ℕ∞) :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
      (Ideal.span {g}) p hp
  exact ⟨p, inferInstance, le_antisymm hupp hlow,
    hgle (Ideal.subset_span (by simp)), hpm⟩

end Negativity
