import Negativity.LocalFractionLength
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A finite integral curve map above a regular one-dimensional local ring
is flat, and its scheme-theoretic fiber has the expected weighted local
length. The source algebra may be singular. -/

noncomputable section

namespace Negativity

/-- Injectivity into an integral source algebra makes a finite algebra over
a principal ideal domain flat; no normality of the source is required. -/
theorem finiteDomainAlgebra_flat_of_pid
    (R S : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S)) : Module.Flat R S := by
  haveI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

/-- For a finite integral extension of a PID, the sum of the local fiber
lengths times residue degrees is the generic rank. This formulation uses
Mathlib's `ramificationIdx`, whose definition is a local quotient length;
it does not assume the source local rings are DVRs. -/
theorem finiteDomainAlgebra_weighted_fiber_length
    (R S : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] :
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    ∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R =
      Module.finrank R S := by
  letI : Module.Flat R S := finiteDomainAlgebra_flat_of_pid R S hinj
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  exact p.sum_ramification_inertia_eq_finrank S

/-- The same identity with the local quotient lengths displayed explicitly.
Those lengths remain the correct multiplicities at singular source points. -/
theorem finiteDomainAlgebra_weighted_quotient_length
    (R S : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] :
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    ∑ q : p.primesOver S,
      (Module.length (Localization.AtPrime q.1)
        (Localization.AtPrime q.1 ⧸
          p.map (algebraMap R (Localization.AtPrime q.1)))).toNat *
        q.1.inertiaDeg R = Module.finrank R S := by
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  rw [← finiteDomainAlgebra_weighted_fiber_length R S hinj p]
  apply Finset.sum_congr rfl
  intro q _
  rw [Ideal.ramificationIdx_eq (R := R) (S := S) p q.1]

/-- Any two fibers of the same finite integral map to a PID have equal
residue-degree-weighted local lengths. The source algebra may be singular. -/
theorem finiteDomainAlgebra_two_fiber_lengths_eq
    (R S : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p q : Ideal R) [p.IsPrime] [q.IsPrime] :
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    letI : Fintype (q.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) q).fintype
    (∑ r : p.primesOver S,
      (Module.length (Localization.AtPrime r.1)
        (Localization.AtPrime r.1 ⧸
          p.map (algebraMap R (Localization.AtPrime r.1)))).toNat *
        r.1.inertiaDeg R) =
    (∑ r : q.primesOver S,
      (Module.length (Localization.AtPrime r.1)
        (Localization.AtPrime r.1 ⧸
          q.map (algebraMap R (Localization.AtPrime r.1)))).toNat *
        r.1.inertiaDeg R) := by
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  letI : Fintype (q.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) q).fintype
  exact (finiteDomainAlgebra_weighted_quotient_length R S hinj p).trans
    (finiteDomainAlgebra_weighted_quotient_length R S hinj q).symm

end Negativity
