import Negativity.FiniteMapDegreeSemanticFiberScalar

/-! The rational-coefficient projection formula expressed by actual
scheme-theoretic local fiber quotient lengths. The finite source algebra
may be singular. -/

noncomputable section

namespace Negativity

theorem finiteDomainAlgebra_weighted_localLength_scalar
    (R S : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] (a : ℚ) :
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    ∑ q : p.primesOver S,
      ((Module.length (Localization.AtPrime q.1)
        (Localization.AtPrime q.1 ⧸
          p.map (algebraMap R (Localization.AtPrime q.1)))).toNat : ℚ) * a *
        (q.1.inertiaDeg R : ℚ) =
      (Module.finrank R S : ℚ) * a := by
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  have h := finiteDomainAlgebra_weighted_quotient_length R S hinj p
  calc
    (∑ q : p.primesOver S,
      ((Module.length (Localization.AtPrime q.1)
        (Localization.AtPrime q.1 ⧸
          p.map (algebraMap R (Localization.AtPrime q.1)))).toNat : ℚ) * a *
        (q.1.inertiaDeg R : ℚ)) =
      (∑ q : p.primesOver S,
        ((Module.length (Localization.AtPrime q.1)
          (Localization.AtPrime q.1 ⧸
            p.map (algebraMap R (Localization.AtPrime q.1)))).toNat *
              q.1.inertiaDeg R : ℕ)) * a := by
        push_cast
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ = (Module.finrank R S : ℚ) * a := by
      congr 1
      exact_mod_cast h

end Negativity
