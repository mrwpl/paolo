import Negativity.TargetInterface

/-!
The local algebra step of Stacks 33.17.3: an integral birational algebra
inside the fraction field of an integrally closed domain is the domain
itself.  Finite algebras are integral, so this applies to a finite
birational morphism after passing to affine normal charts.
-/

noncomputable section

namespace Negativity

theorem integral_birational_algebraMap_surjective
    {R B K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [CommRing K] [Algebra R B] [Algebra R K]
    [IsFractionRing R K] [Algebra.IsIntegral R B]
    (j : B →ₐ[R] K) (hj : Function.Injective j) :
    Function.Surjective (algebraMap R B) := by
  intro b
  have hint : IsIntegral R (j b) :=
    (Algebra.IsIntegral.isIntegral b).map j
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨a, hj ?_⟩
  simpa using ha

/-- A finite birational normal-domain algebra is actually the base ring.
The finiteness hypothesis implies integrality through Mathlib's standard
`Algebra.IsIntegral.of_finite` instance. -/
theorem finite_birational_algebraMap_bijective
    {R B K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [CommRing K] [Algebra R B] [Algebra R K]
    [IsFractionRing R K] [Module.Finite R B]
    (j : B →ₐ[R] K) (hj : Function.Injective j) :
    Function.Bijective (algebraMap R B) := by
  constructor
  · intro a b hab
    apply IsFractionRing.injective R K
    have h := congrArg j hab
    simpa using h
  · exact integral_birational_algebraMap_surjective j hj

end Negativity
