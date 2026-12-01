import Negativity.DegreeSemanticAmbientPullbackGenericCoordinate
import Negativity.DegreeSemanticAmbientPullbackStalkBasis
import Negativity.ProjectivitySemanticStacksWeilComparison
import Negativity.CechPullback

/-! The Chow/Riemann–Roch Stacks Weil divisor of the pulled generic frame
has the same local order as the actual Cartier transition unit. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.exists_pullbackAssociated_newWeil_order
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (Z : AlgebraicGeometry.PrimeDivisor C)
    (W : Y.affineOpens)
    (hW₀ : W.1 ≤ P.chart y₀)
    (hWy : W.1 ≤ P.chart (i.base Z.genericPoint))
    (hηW : i.base (genericPoint C) ∈ W.1) :
    let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
    ∃ a : Γ(Y, W.1), IsUnit a ∧
      (letI : Nonempty W.1 := ⟨⟨i.base (genericPoint C), hηW⟩⟩
       Y.germToFunctionField W.1 a =
         P.equation (i.base Z.genericPoint) / P.equation y₀) ∧
      (weilDivisorOfMeromorphicSection
        (fun x => isTrivializedNear_of_isInvertible N x)
        (P.pullbackAssociated_genericFrame i y₀ h₀)).val (oldPrimeToNew Z) =
        C.ord (regularGermImage i (genericPoint C) W.1 hηW a) Z.genericPoint := by
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : Nonempty W.1 := ⟨⟨i.base (genericPoint C), hηW⟩⟩
  letI : Nonempty (i ⁻¹ᵁ W.1) := ⟨⟨genericPoint C, hηW⟩⟩
  obtain ⟨a, haUnit, haRat, hcoord⟩ :=
    P.exists_pullbackAssociated_genericCoordinate i y₀ h₀ Z.genericPoint
      W hW₀ hWy hηW
  refine ⟨a, haUnit, haRat, ?_⟩
  let m := N.presheaf.germ (i ⁻¹ᵁ P.chart (i.base Z.genericPoint))
      Z.genericPoint (P.mem_chart _)
      (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
        i P.associatedModuleSheaf (P.chart (i.base Z.genericPoint))
        (P.associatedChartSectionsEquivAll (i.base Z.genericPoint) le_rfl 1))
  have hbasis : IsStalkBasis N Z.genericPoint m :=
    P.pullbackAssociated_chart_stalkBasis i (i.base Z.genericPoint)
      Z.genericPoint (P.mem_chart _)
  have hlocal : IsTrivializedNear N (oldPrimeToNew Z).genericPoint :=
    isTrivializedNear_of_isInvertible N _
  have hcoord' : IsCoordinateAt N (oldPrimeToNew Z).genericPoint
      (P.pullbackAssociated_genericFrame i y₀ h₀)
      (C.germToFunctionField (i ⁻¹ᵁ W.1) (i.app W.1 a)) :=
    ⟨m, hbasis, hcoord⟩
  rw [weilDivisorOfMeromorphicSection_apply,
    orderOfVanishing_eq hlocal hcoord']
  rw [regularGermImage_eq_germToFunctionField]
  rw [oldPrimeToNew_genericPoint]

end Negativity
