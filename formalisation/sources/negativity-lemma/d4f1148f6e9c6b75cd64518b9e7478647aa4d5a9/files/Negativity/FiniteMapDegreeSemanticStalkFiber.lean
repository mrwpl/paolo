import Negativity.FiniteMapDegreeSemanticStalkParameter
import Negativity.FiniteMapDegreeSemanticDedekindFiber
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! The weighted fiber formula for a uniformizer in the target local
ring. It works on any Dedekind affine target ring, even when its closed
point ideal is not globally principal. -/

noncomputable section

namespace Negativity

theorem finiteDomainAlgebra_stalkParameter_weighted_fiber_scalar
    (R S : Type*) [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime]
    (t : Localization.AtPrime p)
    (ht : IsLocalRing.maximalIdeal (Localization.AtPrime p) = Ideal.span {t})
    (a : ℚ) :
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    ∑ q : p.primesOver S, (
      letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q.1) :=
        Localization.AtPrime.algebraOfLiesOver p q.1
      ((Ring.ord (Localization.AtPrime q.1)
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q.1) t)).toNat : ℚ) *
        a * (q.1.inertiaDeg R : ℚ)) =
      (Module.finrank R S : ℚ) * a := by
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  calc
    (∑ q : p.primesOver S, (
      letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q.1) :=
        Localization.AtPrime.algebraOfLiesOver p q.1
      ((Ring.ord (Localization.AtPrime q.1)
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q.1) t)).toNat : ℚ) *
        a * (q.1.inertiaDeg R : ℚ))) =
      ∑ q : p.primesOver S,
        (q.1.ramificationIdx R : ℚ) * a * (q.1.inertiaDeg R : ℚ) := by
          apply Finset.sum_congr rfl
          intro q _
          rw [finiteMap_stalkParameter_order_eq_ramificationIdx R S p q.1 t ht]
    _ = (Module.finrank R S : ℚ) * a :=
      finiteDomainAlgebra_dedekind_weighted_fiber_scalar R S hinj p a

/-- A nonzero prime of a Dedekind domain admits a genuine parameter
in its local ring. -/
theorem dedekind_nonzeroPrime_exists_stalkParameter
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) :
    ∃ t : Localization.AtPrime p,
      IsLocalRing.maximalIdeal (Localization.AtPrime p) = Ideal.span {t} := by
  letI : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      R hp (Localization.AtPrime p)
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible
    (Localization.AtPrime p)
  exact ⟨t, ht.maximalIdeal_eq⟩

end Negativity
