import Negativity.DegreeSemanticAmbientPullbackRegularFrame
import Negativity.DegreeSemanticAmbientPullbackGenericCoordinate
import Negativity.DegreeSemanticAmbientPullbackOrderFromCoordinate
import Negativity.CechPullback

/-! The actual pulled Cartier transition computes the Stacks order of
vanishing of the distinguished meromorphic section at every prime divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.exists_pullbackAssociated_meromorphic_order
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
    ∃ a : Γ(Y, W.1), IsUnit a ∧
      (letI : Nonempty W.1 := ⟨⟨i.base (genericPoint C), hηW⟩⟩
       Y.germToFunctionField W.1 a =
         P.equation (i.base Z.genericPoint) / P.equation y₀) ∧
      orderOfVanishingMeromorphic C N
          (P.pullbackAssociated_meromorphicFrame i y₀ h₀)
          (P.pullbackAssociated_meromorphicFrame_regular i y₀ h₀) Z =
        C.ord (regularGermImage i (genericPoint C) W.1 hηW a) Z.genericPoint := by
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : N.IsQuasicoherent := isQuasicoherent_of_isInvertible N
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
  have hbasis₀ := P.pullbackAssociated_chart_stalkBasis i y₀
    (genericPoint C) h₀
  have horder := orderOfVanishingMeromorphic_eq_ord_of_genericCoordinate
    N (P.pullbackAssociated_genericFrame i y₀ h₀) hbasis₀.injective
    Z m hbasis (C.germToFunctionField (i ⁻¹ᵁ W.1) (i.app W.1 a)) hcoord
  rw [regularGermImage_eq_germToFunctionField] 
  exact horder

end Negativity
