import Negativity.DegreeSemanticPrincipalSingular
import Negativity.ProjectivitySemanticStacksWeilComparison
import Negativity.ProjectivitySemanticStacksCycle
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.PrincipalDivisor

/-! The principal-divisor correction in Stacks' meromorphic-section ratio
identity has degree zero on every possibly singular proper integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

theorem stacksPrincipalDivisor_eq_projectPrincipal
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    [IsNoetherian C]
    (r : (Stacks.Chow.rationalFunctions C)ˣ) :
    stacksWeilToQWeil (oldWeilToNew (principalDivisor C r)) =
      principalQWeilDivisor C
        ((Stacks.Chow.rationalFunctionsEquivFunctionField C).val r) := by
  apply Subtype.ext
  ext x
  by_cases hx : Order.coheight x = 1
  · let Z : AlgebraicGeometry.PrimeDivisor C :=
      AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hx
    have hZ : Z.genericPoint = x :=
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne x hx
    rw [← hZ, ← oldPrimeToNew_genericPoint Z,
      stacksWeilToQWeil_genericPoint,
      oldWeilToNew_apply_oldPrimeToNew, principalDivisor_apply,
      principalQWeilDivisor_apply]
    rw [oldPrimeToNew_genericPoint]
  · rw [stacksWeilToQWeil_apply,
      Stacks.Chow.weilDivisorCoeff_eq_zero_of_coheight_ne_one _ hx,
      principalQWeilDivisor_apply,
      Scheme.ord_eq_zero_of_coheight_neq_one hx]

theorem stacksPrincipalDivisor_curveWeilDegree_zero
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (r : (Stacks.Chow.rationalFunctions C)ˣ) :
    curveWeilDegree sC
      (stacksWeilToQWeil (oldWeilToNew (principalDivisor C r))) = 0 := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  rw [stacksPrincipalDivisor_eq_projectPrincipal r]
  exact principalCurveDegree_proper_integral_curve k C sC hC
    ((Stacks.Chow.rationalFunctionsEquivFunctionField C).val r)

end Negativity
