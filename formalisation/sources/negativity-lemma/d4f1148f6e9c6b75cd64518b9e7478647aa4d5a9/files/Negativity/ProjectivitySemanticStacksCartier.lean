import Negativity.ProjectivitySemanticStacksLocalEquation
import Negativity.ProjectivitySemanticStacksCycle
import Negativity.ProjectivitySemanticStacksWeilComparison

/-! The Weil divisor of a regular meromorphic section of an invertible Stacks
module is Cartier in the project's rational-cycle interface. -/

noncomputable section

open AlgebraicGeometry TopologicalSpace Order

namespace Negativity

universe u

theorem stacksMeromorphicDivisor_isCartier
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s) :
    IsCartier (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))) := by
  intro x
  obtain ⟨W, hxW, a, ha, hord⟩ :=
    stacksMeromorphicDivisor_exists_local_equation L s hs x
  refine ⟨W, hxW, a, ha, ?_⟩
  intro z hzW
  by_cases hz : coheight z = 1
  · let Z : PrimeDivisor Y := PrimeDivisor.ofCoheightOne z hz
    have hZ : Z.genericPoint = z := PrimeDivisor.genericPoint_ofCoheightOne z hz
    have hZW : Z.genericPoint ∈ W := by simpa [hZ] using hzW
    have h := hord Z hZW
    rw [← hZ]
    have hc := stacksWeilToQWeil_genericPoint
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))
      (oldPrimeToNew Z)
    rw [oldPrimeToNew_genericPoint, oldWeilToNew_apply_oldPrimeToNew] at hc
    exact hc.trans (congrArg (fun v : ℤ => (v : ℚ)) h)
  · have hcoeff : Stacks.Chow.weilDivisorCoeff
        (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs)).val z = 0 :=
      Stacks.Chow.weilDivisorCoeff_eq_zero_of_coheight_ne_one _ hz
    simp [hcoeff, Y.ord_eq_zero_of_coheight_neq_one hz]

/-- Every Stacks invertible module on an integral locally Noetherian scheme
gives a Cartier divisor in the project's rational-cycle sense. -/
theorem stacksInvertible_exists_projectCartierDivisor
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L] :
    ∃ A : QWeilDivisor Y, IsCartier A := by
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral Y L
  exact ⟨stacksWeilToQWeil (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs)),
    stacksMeromorphicDivisor_isCartier L s hs⟩

end Negativity
