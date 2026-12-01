import Negativity.JapanesePolynomialCharZero
import Negativity.JapanesePolynomialArbitraryPoschar

/-! The Japanese property of `k[T]` for every field `k`, without any
restriction on characteristic or separability of finite extensions. -/

noncomputable section

namespace Negativity

universe u v

/-- The integral closure of `k[T]` in every finite extension of `k(T)`
is a finite `k[T]`-module, for an arbitrary field and arbitrary extension.
In positive characteristic this includes inseparable extensions. -/
theorem finite_integralClosure_polynomial
    (k : Type u) (L : Type v)
    [Field k] [Field L]
    [Algebra (FractionRing (Polynomial k)) L]
    [FiniteDimensional (FractionRing (Polynomial k)) L]
    [Algebra (Polynomial k) L]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) L] :
    Module.Finite (Polynomial k) (integralClosure (Polynomial k) L) := by
  rcases CharP.exists' k with hzero | ⟨p, hprime, hp⟩
  · letI : CharZero k := hzero
    exact finite_integralClosure_polynomial_charZero k L
  · letI : Fact p.Prime := hprime
    letI : CharP k p := hp
    exact finite_integralClosure_polynomial_poschar k L p

end Negativity
