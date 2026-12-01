import Negativity.JapanesePolynomialConstants
import Negativity.JapaneseVariableRoot
import Negativity.JapaneseFiniteRingMapFraction

/-! Finite normalization in a rational function field after simultaneous
finite constant extension and a finite variable-power map. -/

noncomputable section

namespace Negativity

universe u v

/-- The map `k[T] → k'[U]` sending coefficients through a finite extension
and `T` to `U^n` is finite. No separability assumption is used. -/
theorem polynomial_finite_of_constants_and_variable_power
    (k : Type u) (k' : Type v)
    [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
    (n : ℕ) (hn : 0 < n) :
    ((Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ n)).comp
      (Polynomial.mapRingHom (algebraMap k k'))).Finite := by
  let ψ : Polynomial k →+* Polynomial k' :=
    Polynomial.mapRingHom (algebraMap k k')
  let ρ : Polynomial k' →+* Polynomial k' :=
    Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ n)
  have hψ : ψ.Finite := by
    letI : Algebra (Polynomial k) (Polynomial k') := ψ.toAlgebra
    exact polynomial_finite_of_finite_coefficient_extension k k'
  have hρ : ρ.Finite := polynomial_finite_of_variable_power k' n hn
  exact RingHom.Finite.comp hρ hψ

/-- For every finite field extension `k'/k`, including inseparable ones,
the integral closure of `k[T]` in `k'(U)` is finite under the map
`T ↦ U^n`. -/
theorem finite_integralClosure_polynomial_constants_power_fraction
    (k : Type u) (k' : Type v)
    [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
    (n : ℕ) (hn : 0 < n) :
    letI : Algebra (Polynomial k) (FractionRing (Polynomial k')) :=
      Algebra.compHom (FractionRing (Polynomial k'))
        ((Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ n)).comp
          (Polynomial.mapRingHom (algebraMap k k')))
    Module.Finite (Polynomial k)
      (integralClosure (Polynomial k) (FractionRing (Polynomial k'))) := by
  exact finite_integralClosure_of_finite_ringHom_normal
    (R := Polynomial k) (S := Polynomial k')
    (K := FractionRing (Polynomial k'))
    ((Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ n)).comp
      (Polynomial.mapRingHom (algebraMap k k')))
    (polynomial_finite_of_constants_and_variable_power k k' n hn)

end Negativity
