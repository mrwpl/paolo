import Negativity.Projectivity
import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClass.WeilDivisorCycle

/-! Translate Stacks' prime-divisor-indexed Weil divisors into the rational
codimension-one cycles used by the Negativity Lemma statement. -/

noncomputable section

open AlgebraicGeometry TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

/-- A Stacks Weil divisor, viewed as the project's rational Weil divisor. -/
def stacksWeilToQWeil {Y : Scheme.{u}} (D : WeilDivisor Y) : QWeilDivisor Y := by
  classical
  let E : AlgebraicCycle Y ℚ :=
    Function.locallyFinsuppWithin.mapRange (fun n : ℤ => (n : ℚ)) (by simp)
      (Stacks.Chow.weilDivisorAlgebraicCycle D)
  refine ⟨E, ?_⟩
  intro x hx
  have hx0 : Stacks.Chow.weilDivisorCoeff D.val x ≠ 0 := by
    intro hz
    apply hx
    simp [E, Stacks.Chow.weilDivisorAlgebraicCycle_apply, hz]
  by_contra hco
  exact hx0 (Stacks.Chow.weilDivisorCoeff_eq_zero_of_coheight_ne_one D.val hco)

@[simp]
theorem stacksWeilToQWeil_apply {Y : Scheme.{u}} (D : WeilDivisor Y) (x : Y) :
    ((stacksWeilToQWeil D : QWeilDivisor Y) : AlgebraicCycle Y ℚ) x =
      (Stacks.Chow.weilDivisorCoeff D.val x : ℚ) := by
  simp [stacksWeilToQWeil, Stacks.Chow.weilDivisorAlgebraicCycle_apply]

@[simp]
theorem stacksWeilToQWeil_genericPoint {Y : Scheme.{u}} (D : WeilDivisor Y)
    (Z : PrimeDivisor Y) :
    ((stacksWeilToQWeil D : QWeilDivisor Y) : AlgebraicCycle Y ℚ) Z.genericPoint =
      (D.val Z : ℚ) := by
  simp

end Negativity
