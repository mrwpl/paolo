import Negativity.FiniteMapDegreeSemanticParameterFiber
import Mathlib.RingTheory.Flat.TorsionFree

/-! Weighted fibers of finite integral maps over a Dedekind domain.
This removes the PID restriction from the target affine chart: a normal
Noetherian curve chart is Dedekind, though generally not principal. -/

noncomputable section

namespace Negativity

/-- A finite integral algebra over a Dedekind domain is flat when the
structure map is injective. The source need not be normal. -/
theorem finiteDomainAlgebra_flat_of_dedekind
    (R S : Type*) [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S)) : Module.Flat R S := by
  haveI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  infer_instance

/-- A finite integral algebra over a Dedekind domain has constant
residue-degree-weighted fiber length, equal to its generic rank. The
ramification index is defined by local quotient length, so this also
applies to a singular source curve. -/
theorem finiteDomainAlgebra_dedekind_weighted_fiber_length
    (R S : Type*) [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] :
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    ∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R =
      Module.finrank R S := by
  letI : Module.Flat R S := finiteDomainAlgebra_flat_of_dedekind R S hinj
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  exact p.sum_ramification_inertia_eq_finrank S

/-- The same projection formula with a rational coefficient. -/
theorem finiteDomainAlgebra_dedekind_weighted_fiber_scalar
    (R S : Type*) [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] (a : ℚ) :
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    ∑ q : p.primesOver S,
      (q.1.ramificationIdx R : ℚ) * a * (q.1.inertiaDeg R : ℚ) =
      (Module.finrank R S : ℚ) * a := by
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  calc
    (∑ q : p.primesOver S,
      (q.1.ramificationIdx R : ℚ) * a * (q.1.inertiaDeg R : ℚ)) =
        (∑ q : p.primesOver S,
          ((q.1.ramificationIdx R * q.1.inertiaDeg R : ℕ) : ℚ)) * a := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        push_cast
        ring
    _ = (Module.finrank R S : ℚ) * a := by
      rw [← Nat.cast_sum,
        finiteDomainAlgebra_dedekind_weighted_fiber_length R S hinj p]

end Negativity
