import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! Algebraic reduction for finite normalization of a curve chart. -/

noncomputable section

namespace Negativity

universe u v w

/-- Passing from an integral base to an integral finite-type intermediate
algebra does not change the integral closure inside the fraction field. -/
theorem integralClosure_eq_of_integral_intermediate
    {R : Type u} {S : Type v} {K : Type w}
    [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    [IsScalarTower R S K] [Algebra.IsIntegral R S] :
    integralClosure R K = (integralClosure S K).restrictScalars R := by
  apply Subalgebra.ext
  intro x
  constructor
  · intro hx
    exact hx.tower_top
  · intro hx
    exact isIntegral_trans (R := R) x ((Subalgebra.mem_restrictScalars R).mp hx)

/-- If integral closure is finite over an integral base, it is finite over
every integral intermediate algebra. -/
theorem finite_integralClosure_of_integral_intermediate
    {R : Type u} {S : Type v} {K : Type w}
    [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    [IsScalarTower R S K] [Algebra.IsIntegral R S]
    [Module.Finite R (integralClosure R K)] :
    Module.Finite S (integralClosure S K) := by
  have h : integralClosure R K = (integralClosure S K).restrictScalars R :=
    integralClosure_eq_of_integral_intermediate
  letI : Module.Finite R (integralClosure S K) := by
    change Module.Finite R ((integralClosure S K).restrictScalars R)
    rw [← h]
    infer_instance
  exact Module.Finite.of_restrictScalars_finite R S (integralClosure S K)

/-- The existing separable integral-closure theorem, combined with an integral
intermediate algebra, covers the generically separable branch of the
normalization argument. The arbitrary-field curve theorem also requires
the inseparable branch. -/
theorem finite_integralClosure_of_integral_intermediate_separable
    {R : Type u} {S : Type v} {F K : Type w}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [CommRing S] [Field F] [Field K]
    [Algebra R F] [IsFractionRing R F]
    [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [Algebra R K] [IsScalarTower R F K]
    [Algebra R S] [Algebra S K] [IsScalarTower R S K]
    [Algebra.IsIntegral R S] :
    Module.Finite S (integralClosure S K) := by
  letI : Module.Finite R (integralClosure R K) :=
    IsIntegralClosure.finite R F K (integralClosure R K)
  exact finite_integralClosure_of_integral_intermediate (R := R) (S := S) (K := K)

end Negativity
