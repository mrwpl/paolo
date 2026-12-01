import Negativity.DegreeSemanticGeometricBranchSum
import Mathlib.RingTheory.Length

/-! A local parameter outside the maximal ideal is a unit, so its
principal quotient has length zero after any algebraic pullback. -/

noncomputable section

namespace Negativity

universe u v

theorem unitParameter_pullbackQuotient_length_zero
    (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    {t : R} (ht : t ∉ IsLocalRing.maximalIdeal R) :
    Module.length S (S ⧸ Ideal.span {(algebraMap R S) t}) = 0 := by
  have hu : IsUnit t := IsLocalRing.notMem_maximalIdeal.mp ht
  have huS : IsUnit ((algebraMap R S) t) := hu.map (algebraMap R S)
  have hid : Ideal.span {(algebraMap R S) t} = (⊤ : Ideal S) :=
    Ideal.span_singleton_eq_top.mpr huS
  rw [hid]
  exact Module.length_eq_zero

theorem unitParameter_quotient_length_zero
    (R : Type u) [CommRing R] [IsLocalRing R]
    {t : R} (ht : t ∉ IsLocalRing.maximalIdeal R) :
    Module.length R (R ⧸ Ideal.span {t}) = 0 := by
  simpa using unitParameter_pullbackQuotient_length_zero R R ht

end Negativity
