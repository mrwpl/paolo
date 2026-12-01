import Negativity.DegreeSemanticAmbientPullbackNewWeilCoefficient
import Negativity.DegreeSemanticAmbientPullbackTransition
import Negativity.ProjectivitySemanticStacksCycle

/-! The signed Cartier transition divisor on any integral curve is exactly
the rationalized Stacks Weil divisor of the reference meromorphic section of
the genuine pulled associated sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.associatedDivisor_eq_newPulledMeromorphicDivisor
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
    P.associatedRationalSectionDivisorFrom i y₀ h₀ =
      stacksWeilToQWeil (weilDivisorOfMeromorphicSection
        (fun x => isTrivializedNear_of_isInvertible N x)
        (P.pullbackAssociated_genericFrame i y₀ h₀)) := by
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  dsimp only
  apply Subtype.ext
  ext x
  by_cases hx : Order.coheight x = 1
  · let Z : AlgebraicGeometry.PrimeDivisor C :=
      AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hx
    have hZ : Z.genericPoint = x :=
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne x hx
    rw [← hZ]
    obtain ⟨W, V, hηW, hWcharts, hηV, hVpre⟩ :=
      P.exists_affine_transition_neighborhood i y₀ h₀ Z.genericPoint
    have hcoeff := P.associatedDivisor_eq_newPulledMeromorphicCoefficient
      i y₀ h₀ Z W (hWcharts.trans inf_le_left)
      (hWcharts.trans inf_le_right) hηW
    rw [← oldPrimeToNew_genericPoint Z, stacksWeilToQWeil_genericPoint]
    exact hcoeff
  · have hzero :
        ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
          AlgebraicCycle C ℚ) x = 0 := by
      by_contra hne
      exact hx ((P.associatedRationalSectionDivisorFrom i y₀ h₀).property hne)
    rw [hzero, stacksWeilToQWeil_apply]
    rw [Stacks.Chow.weilDivisorCoeff_eq_zero_of_coheight_ne_one _ hx]
    norm_num

end Negativity
