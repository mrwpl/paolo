import Negativity.FiniteFlatCurveFiber

/-! The finite-flat fiber identity as the local projection formula for a
rational divisor coefficient. This works for singular finite integral
source algebras and arbitrary residue characteristics. -/

noncomputable section

namespace Negativity

theorem finiteDomainAlgebra_weighted_fiber_scalar
    (R S : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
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
  have h := finiteDomainAlgebra_weighted_fiber_length R S hinj p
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
      congr 1
      exact_mod_cast h

end Negativity
