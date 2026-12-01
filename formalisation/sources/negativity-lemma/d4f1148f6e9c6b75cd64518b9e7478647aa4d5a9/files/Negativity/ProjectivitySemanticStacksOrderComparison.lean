import Negativity.ProjectivitySemanticStacksCartier
import Negativity.CartierPresentation

/-! The local equation of a project Cartier presentation of a Stacks
meromorphic-section divisor has exactly the Stacks codimension-one order. -/

noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.stacks_meromorphic_order_eq_equation
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))))
    (Z : PrimeDivisor Y) :
    orderOfVanishingMeromorphic Y L s hs Z =
      Y.ord (P.equation Z.genericPoint) Z.genericPoint := by
  have hP := P.order_eq Z.genericPoint Z.genericPoint
    (P.mem_chart Z.genericPoint)
  have hC :
      ((stacksWeilToQWeil
        (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs)) :
        QWeilDivisor Y) : AlgebraicCycle Y ℚ) Z.genericPoint =
        ((weilDivisorOfMeromorphicSection Y L s hs).val Z : ℚ) := by
    rw [← oldPrimeToNew_genericPoint Z,
      stacksWeilToQWeil_genericPoint,
      oldWeilToNew_apply_oldPrimeToNew]
  rw [hC] at hP
  change (orderOfVanishingMeromorphic Y L s hs Z : ℚ) = _ at hP
  exact_mod_cast hP

end Negativity
