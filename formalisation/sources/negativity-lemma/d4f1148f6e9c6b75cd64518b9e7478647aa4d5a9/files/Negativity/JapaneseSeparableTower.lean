import Negativity.NormalizationFiniteReduction
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! Finiteness of normalization through a purely inseparable stage followed
by a separable field extension. -/

noncomputable section

namespace Negativity

universe u v w z

/-- Once the integral closure is finite in an intermediate finite field
extension, a subsequent finite separable extension preserves finiteness of
the original base's integral closure. This is the separable second stage in
the Japanese-property reduction. -/
theorem finite_integralClosure_of_finite_separable_tower
    {R : Type u} {F : Type v} {P : Type w} {M : Type z}
    [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field F] [Field P] [Field M]
    [Algebra R F] [IsFractionRing R F]
    [Algebra F P] [FiniteDimensional F P]
    [Algebra P M] [FiniteDimensional P M] [Algebra.IsSeparable P M]
    [Algebra R P] [IsScalarTower R F P]
    [Algebra R M] [IsScalarTower R P M]
    [Module.Finite R (integralClosure R P)] :
    Module.Finite R (integralClosure R M) := by
  let S := integralClosure R P
  letI : Algebra S M := Algebra.compHom M (algebraMap S P)
  letI : SMul S M := (inferInstance : Algebra S M).toSMul
  haveI : IsScalarTower S P M := by
    exact IsScalarTower.of_algebraMap_eq' (R := S) (S := P) (A := M) rfl
  haveI : IsScalarTower R S M := by
    exact IsScalarTower.to₁₂₄ R S P M
  letI : IsFractionRing S P :=
    integralClosure.isFractionRing_of_finite_extension F P
  letI : IsIntegrallyClosed S :=
    integralClosure.isIntegrallyClosedOfFiniteExtension F
  letI : IsNoetherianRing S :=
    IsNoetherianRing.of_finite R S
  letI : Module.Finite S (integralClosure S M) :=
    IsIntegralClosure.finite S P M (integralClosure S M)
  letI : Module.Finite R (integralClosure S M) :=
    Module.Finite.trans S (integralClosure S M)
  have hEq : integralClosure R M = (integralClosure S M).restrictScalars R :=
    integralClosure_eq_of_integral_intermediate
      (R := R) (S := S) (K := M)
  rw [hEq]
  change Module.Finite R (integralClosure S M)
  infer_instance

end Negativity
