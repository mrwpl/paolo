import Negativity.FiniteMapDegreeSemanticParameterOrder

/-! The local projection formula stated with actual orders of a pulled
target parameter. This is the pointwise algebraic form of finite-map
divisor-degree scaling, valid for singular source algebras. -/

noncomputable section

namespace Negativity

theorem finiteDomainAlgebra_parameter_order_weighted_sum
    (R S : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] (t : R) (hp : p = Ideal.span {t})
    (a : ℚ) :
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    ∑ q : p.primesOver S,
      ((Ring.ord (Localization.AtPrime q.1)
        (algebraMap R (Localization.AtPrime q.1) t)).toNat : ℚ) * a *
        (q.1.inertiaDeg R : ℚ) =
      (Module.finrank R S : ℚ) * a := by
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  calc
    (∑ q : p.primesOver S,
      ((Ring.ord (Localization.AtPrime q.1)
        (algebraMap R (Localization.AtPrime q.1) t)).toNat : ℚ) * a *
          (q.1.inertiaDeg R : ℚ)) =
      ∑ q : p.primesOver S,
        (q.1.ramificationIdx R : ℚ) * a * (q.1.inertiaDeg R : ℚ) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [finiteMap_localParameter_order_eq_ramificationIdx R S p q.1 t hp]
    _ = (Module.finrank R S : ℚ) * a :=
      finiteDomainAlgebra_weighted_fiber_scalar R S hinj p a

end Negativity
