import Negativity.ProjectivitySemanticStacksCycle
import Negativity.DegreeEulerCycleCast

/-! The rational Weil cycle associated to a Stacks divisor is exactly its
integer cycle with coefficients cast to rational numbers. -/

noncomputable section

open AlgebraicGeometry Stacks.Divisors

namespace Negativity

universe u

theorem stacksWeilToQWeil_eq_intCast {C : Scheme.{u}} (D : WeilDivisor C) :
    ((stacksWeilToQWeil D : QWeilDivisor C) : AlgebraicCycle C ℚ) =
      Function.locallyFinsuppWithin.mapRange
        (fun n : ℤ => (n : ℚ)) (by simp)
        (Stacks.Chow.weilDivisorAlgebraicCycle D) := by
  ext x
  simp [Stacks.Chow.weilDivisorAlgebraicCycle_apply]

theorem curveWeilDegree_stacksWeilToQWeil
    {k : Type u} [Field k] {C : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (D : WeilDivisor C) :
    curveWeilDegree sC (stacksWeilToQWeil D) =
      (letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
       ((AlgebraicCycle.degree sC
        (Stacks.Chow.weilDivisorAlgebraicCycle D) : ℤ) : ℚ)) := by
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
  unfold curveWeilDegree
  rw [stacksWeilToQWeil_eq_intCast]
  exact (algebraicCycle_degree_intCast sC
    (Stacks.Chow.weilDivisorAlgebraicCycle D)).symm

end Negativity
