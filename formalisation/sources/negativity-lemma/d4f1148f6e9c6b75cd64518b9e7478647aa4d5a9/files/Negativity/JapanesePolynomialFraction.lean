import Negativity.JapanesePolynomialConstants

/-! The finite-constant-extension part of the Japanese route. -/

noncomputable section

namespace Negativity

universe u v

/-- The integral closure of `k[T]` inside the rational function field of
`k'[T]` is finite for every finite coefficient-field extension `k'/k`, even
when that extension is inseparable. -/
theorem finite_integralClosure_polynomial_coefficient_fraction
    (k : Type u) (k' : Type v)
    [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] :
    letI : Algebra (Polynomial k) (FractionRing (Polynomial k')) :=
      Algebra.compHom (FractionRing (Polynomial k'))
        (Polynomial.mapRingHom (algebraMap k k'))
    Module.Finite (Polynomial k)
      (integralClosure (Polynomial k) (FractionRing (Polynomial k'))) := by
  letI : Algebra (Polynomial k) (Polynomial k') :=
    (Polynomial.mapRingHom (algebraMap k k')).toAlgebra
  letI : Algebra (Polynomial k) (FractionRing (Polynomial k')) :=
    Algebra.compHom (FractionRing (Polynomial k'))
      (Polynomial.mapRingHom (algebraMap k k'))
  letI : SMul (Polynomial k) (FractionRing (Polynomial k')) :=
    (inferInstance : Algebra (Polynomial k) (FractionRing (Polynomial k'))).toSMul
  haveI : IsScalarTower (Polynomial k) (Polynomial k')
      (FractionRing (Polynomial k')) := by
    exact IsScalarTower.of_algebraMap_eq'
      (R := Polynomial k) (S := Polynomial k')
      (A := FractionRing (Polynomial k')) rfl
  letI : Module.Finite (Polynomial k) (Polynomial k') :=
    polynomial_finite_of_finite_coefficient_extension k k'
  letI : Algebra.IsIntegral (Polynomial k) (Polynomial k') :=
    Algebra.IsIntegral.of_finite (Polynomial k) (Polynomial k')
  exact finite_integralClosure_of_finite_normal_overring
    (R := Polynomial k) (S := Polynomial k')
    (K := FractionRing (Polynomial k'))

end Negativity
