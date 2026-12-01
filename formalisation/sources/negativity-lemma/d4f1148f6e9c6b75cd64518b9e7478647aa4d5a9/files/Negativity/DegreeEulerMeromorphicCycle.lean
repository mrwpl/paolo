import Negativity.DegreeEulerCycleDegree
import Negativity.DegreeEulerWeilCast
import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.DivisorCycle

/-! The integer cycle of a meromorphic section is the cycle of its Stacks
Weil divisor. This is a definitional bridge for the Euler comparison. -/

noncomputable section

open AlgebraicGeometry Stacks.Chow Stacks.Divisors

namespace Negativity

universe u

theorem meromorphicDivisorCycle_eq_weilDivisorAlgebraicCycle
    {k : Type u} [Field k] {C : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [LocallyOfFiniteType sC]
    [IsIntegral C] [IsLocallyNoetherian C]
    (hdelta : schemeDeltaDimension (fieldChowSituation k) sC = ((1 : ℤ) : EInt))
    {L : C.Modules} (hL : ∀ x : C, IsTrivializedNear L x)
    (s : L.presheaf.stalk (genericPoint C)) :
    ((meromorphicDivisorCycle (fieldChowSituation k) sC hdelta hL s).val :
        AlgebraicCycle C ℤ) =
      weilDivisorAlgebraicCycle (weilDivisorOfMeromorphicSection hL s) := by
  rfl

theorem meromorphicCycleDegree_intCast_eq_curveWeilDegree
    {k : Type u} [Field k] {C : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    [IsIntegral C] [IsLocallyNoetherian C]
    (hdelta : schemeDeltaDimension (fieldChowSituation k) sC = ((1 : ℤ) : EInt))
    {L : C.Modules} (hL : ∀ x : C, IsTrivializedNear L x)
    (s : L.presheaf.stalk (genericPoint C)) :
    ((cycleDegree (fieldChowSituation k) sC (IsLocalRing.closedPoint k)
      (meromorphicDivisorCycle (fieldChowSituation k) sC hdelta hL s).val : ℤ) : ℚ) =
      curveWeilDegree sC
        (stacksWeilToQWeil (weilDivisorOfMeromorphicSection hL s)) := by
  have hcycle := stacksCycleDegree_closedPoint_eq_algebraicCycleDegree sC
    (meromorphicDivisorCycle (fieldChowSituation k) sC hdelta hL s).val
  have hcast := curveWeilDegree_stacksWeilToQWeil sC
    (weilDivisorOfMeromorphicSection hL s)
  rw [hcycle]
  rw [meromorphicDivisorCycle_eq_weilDivisorAlgebraicCycle sC hdelta hL s]
  exact hcast.symm

end Negativity
