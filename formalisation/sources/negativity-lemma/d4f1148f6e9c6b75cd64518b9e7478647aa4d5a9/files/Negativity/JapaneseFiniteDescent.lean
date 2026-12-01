import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Finiteness descent for integral closures inside a larger field.

This is one algebraic ingredient in the Japanese-property route. It uses no
separability or characteristic assumption. -/

noncomputable section

namespace Negativity

universe u v w

/-- If an integral closure is finite in a larger field, it is finite in an
embedded subfield. The noetherian hypothesis makes submodules of the finite
ambient module finite. -/
theorem finite_integralClosure_of_field_embedding
    {R : Type u} {L : Type v} {M : Type w}
    [CommRing R] [IsNoetherianRing R]
    [Field L] [Field M] [Algebra R L] [Algebra R M]
    (f : L →ₐ[R] M)
    [Module.Finite R (integralClosure R M)] :
    Module.Finite R (integralClosure R L) := by
  letI : IsNoetherian R (integralClosure R M) :=
    isNoetherian_of_isNoetherianRing_of_finite R (integralClosure R M)
  exact Module.Finite.of_injective
    f.mapIntegralClosure.toLinearMap
    (by
      intro x y hxy
      apply Subtype.ext
      exact f.injective (congrArg Subtype.val hxy))

/-- A finite normal domain between a base ring and its fraction field realizes
the base ring's integral closure in that field. This is the algebraic final step
when an explicit finite normal overring has been constructed. -/
theorem finite_integralClosure_of_finite_normal_overring
    {R : Type u} {S : Type v} {K : Type w}
    [CommRing R] [CommRing S] [IsDomain S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    [IsScalarTower R S K]
    [Algebra.IsIntegral R S] [Module.Finite R S]
    [IsIntegrallyClosed S] [IsFractionRing S K] :
    Module.Finite R (integralClosure R K) := by
  letI : IsIntegralClosure S R K := inferInstance
  let e : integralClosure R K ≃ₐ[R] S :=
    IsIntegralClosure.equiv R (integralClosure R K) K S
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- The zero-variable case: an integral closure inside a finite ambient
module over a Noetherian ring is finite, regardless of separability. -/
theorem finite_integralClosure_of_finite_ambient
    {R : Type u} {L : Type v}
    [CommRing R] [IsNoetherianRing R]
    [CommRing L] [Algebra R L] [Module.Finite R L] :
    Module.Finite R (integralClosure R L) := by
  letI : IsNoetherian R L :=
    isNoetherian_of_isNoetherianRing_of_finite R L
  exact Module.Finite.of_injective
    (integralClosure R L).val.toLinearMap
    Subtype.val_injective

end Negativity
