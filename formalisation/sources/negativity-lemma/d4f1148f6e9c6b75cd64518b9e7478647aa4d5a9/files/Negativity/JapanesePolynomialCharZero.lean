import Negativity.NormalizationFiniteReduction
import Mathlib.FieldTheory.Perfect

/-! The characteristic-zero case of finiteness of the integral closure of a
polynomial ring in an arbitrary finite extension of its rational function field. -/

noncomputable section

namespace Negativity

universe u v

/-- In characteristic zero, every finite extension of `k(T)` is separable,
so the finite integral-closure theorem for normal Noetherian domains applies. -/
theorem finite_integralClosure_polynomial_charZero
    (k : Type u) (L : Type v)
    [Field k] [CharZero k] [Field L]
    [Algebra (FractionRing (Polynomial k)) L]
    [FiniteDimensional (FractionRing (Polynomial k)) L]
    [Algebra (Polynomial k) L]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) L] :
    Module.Finite (Polynomial k) (integralClosure (Polynomial k) L) := by
  let R := Polynomial k
  let F := FractionRing R
  letI : Algebra.IsAlgebraic F L :=
    Algebra.IsAlgebraic.of_finite F L
  letI : Algebra.IsSeparable F L := inferInstance
  exact IsIntegralClosure.finite R F L (integralClosure R L)

end Negativity
