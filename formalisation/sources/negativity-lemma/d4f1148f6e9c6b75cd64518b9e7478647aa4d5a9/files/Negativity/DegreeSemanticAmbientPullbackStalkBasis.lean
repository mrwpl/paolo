import Negativity.DegreeSemanticAmbientPullbackChartBasis
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionPullback

/-! A Cartier chart frame remains a stalk basis after pullback by any
scheme morphism, including one whose image lies in the divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_chart_stalkBasis
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y : Y) (c : C) (hc : i.base c ∈ P.chart y) :
    Stacks.Divisors.IsStalkBasis
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) c
      (((Scheme.Modules.pullback i).obj P.associatedModuleSheaf).presheaf.germ
        (i ⁻¹ᵁ P.chart y) c hc
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
          i P.associatedModuleSheaf (P.chart y)
          (P.associatedChartSectionsEquivAll y le_rfl 1))) := by
  rw [← Stacks.Divisors.pullbackStalk_germ]
  exact (P.associatedChart_basisAt y (i.base c) hc).pullbackStalk

end Negativity
