import Negativity.JapaneseVariableRoot
import Negativity.JapaneseFiniteRingMapFraction

/-! The rational-function-field consequence of the finite power map. -/

noncomputable section

namespace Negativity

universe u

/-- The integral closure of `k[T]` inside `k(U)` is finite when the base map
sends `T` to `U^n`, for every positive `n` and every field `k`. In particular,
the exponent may be a power of the characteristic. -/
theorem finite_integralClosure_polynomial_variable_power_fraction
    (k : Type u) [Field k] (n : ℕ) (hn : 0 < n) :
    letI : Algebra (Polynomial k) (FractionRing (Polynomial k)) :=
      Algebra.compHom (FractionRing (Polynomial k))
        (Polynomial.compRingHom ((Polynomial.X : Polynomial k) ^ n))
    Module.Finite (Polynomial k)
      (integralClosure (Polynomial k) (FractionRing (Polynomial k))) := by
  exact finite_integralClosure_of_finite_ringHom_normal
    (R := Polynomial k) (S := Polynomial k)
    (K := FractionRing (Polynomial k))
    (Polynomial.compRingHom ((Polynomial.X : Polynomial k) ^ n))
    (polynomial_finite_of_variable_power k n hn)

end Negativity
