import Negativity.PushforwardSemanticCoeff

/-! Exceptional prime Weil divisors have zero codimension-one pushforward. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The rational Weil divisor supported at one codimension-one point. -/
def primeWeilCycle {Y : Scheme.{u}} (y : Y)
    (hy : Order.coheight y = 1) (a : ℚ) : QWeilDivisor Y := by
  classical
  exact ⟨Function.locallyFinsuppWithin.single y a,
    AlgebraicCycle.isWeilDivisor_single hy a⟩

theorem pushforwardCycle_exceptional_prime_eq_zero {Y X : Scheme.{u}}
    (f : Y ⟶ X) [QuasiCompact f] (y : Y)
    (hy : Order.coheight y = 1)
    (hex : Order.coheight (f.base y) ≠ 1) (a : ℚ) :
    pushforwardCycle f (primeWeilCycle y hy a) = 0 := by
  classical
  ext x
  rw [pushforwardCycle_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro z
  by_cases hz : z = y
  · subst z
    have hneq : 1 ≠ Order.coheight (f.base y) := Ne.symm hex
    simp [primeWeilCycle, hy, hneq]
  · simp [primeWeilCycle, hz]

end Negativity
