import Negativity.ProjectivitySemanticStacksTensorPower

/-! Rational-cycle conversion commutes with natural multiples of the actual
Weil divisor of a meromorphic section. -/

noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace Negativity

universe u

theorem stacksWeilToQWeil_oldWeilToNew_nsmul
    {Y : Scheme.{u}} (E : AlgebraicGeometry.WeilDivisor Y) (n : ℕ) :
    stacksWeilToQWeil (oldWeilToNew (n • E)) =
      n • stacksWeilToQWeil (oldWeilToNew E) := by
  apply Subtype.ext
  ext z
  change (stacksWeilToQWeil (oldWeilToNew (n • E)) : AlgebraicCycle Y ℚ) z =
    ((AlgebraicCycle.weilDivisors Y ℚ).subtype
      (n • stacksWeilToQWeil (oldWeilToNew E))) z
  rw [map_nsmul]
  simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply]
  by_cases hz : Order.coheight z = 1
  · let Z : Stacks.Divisors.PrimeDivisor Y :=
      Stacks.Divisors.PrimeDivisor.ofCoheightOne z hz
    have hZ : Z.genericPoint = z :=
      Stacks.Divisors.PrimeDivisor.genericPoint_ofCoheightOne z hz
    rw [← hZ]
    simp only [stacksWeilToQWeil_apply]
    simp only [Stacks.Chow.weilDivisorCoeff_genericPoint]
    simp only [nsmul_eq_mul]
    change (((oldWeilToNew (n • E)).val Z : ℤ) : ℚ) =
      (n : ℚ) *
        ((stacksWeilToQWeil (oldWeilToNew E) : AlgebraicCycle Y ℚ) Z.genericPoint)
    rw [stacksWeilToQWeil_apply, Stacks.Chow.weilDivisorCoeff_genericPoint]
    change (((n • E).val (newPrimeToOld Z) : ℤ) : ℚ) =
      (n : ℚ) * ((E.val (newPrimeToOld Z) : ℤ) : ℚ)
    simp
  · have hzero (F : Stacks.Divisors.WeilDivisor Y) :
        Stacks.Chow.weilDivisorCoeff F.val z = 0 :=
      Stacks.Chow.weilDivisorCoeff_eq_zero_of_coheight_ne_one F.val hz
    simp [stacksWeilToQWeil_apply, hzero]

end Negativity
