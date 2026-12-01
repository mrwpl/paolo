import Negativity.JapaneseFiniteDescent

/-! Finite normal overrings presented by a ring homomorphism. -/

noncomputable section

namespace Negativity

universe u v w

/-- A finite ring map into a normal domain gives a finite integral closure
inside that domain's fraction field. The base action on the fraction field is
the composite of the given ring map and the fraction-field inclusion. -/
theorem finite_integralClosure_of_finite_ringHom_normal
    {R : Type u} {S : Type v} {K : Type w}
    [CommRing R] [CommRing S] [IsDomain S] [Field K]
    [Algebra S K] [IsFractionRing S K] [IsIntegrallyClosed S]
    (φ : R →+* S) (hφ : φ.Finite) :
    letI : Algebra R K := Algebra.compHom K φ
    Module.Finite R (integralClosure R K) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra R K := Algebra.compHom K φ
  letI : SMul R K := (inferInstance : Algebra R K).toSMul
  haveI : IsScalarTower R S K := by
    exact IsScalarTower.of_algebraMap_eq' (R := R) (S := S) (A := K) rfl
  letI : Module.Finite R S := by
    exact RingHom.finite_algebraMap.mp (show (algebraMap R S).Finite from hφ)
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  exact finite_integralClosure_of_finite_normal_overring
    (R := R) (S := S) (K := K)

end Negativity
