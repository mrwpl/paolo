import Negativity.DegreeSemanticAmbientPullbackGenericFrame
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder

/-! The generic value of a pulled local Cartier frame is its germ on
any smaller overlap containing the source generic point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_localFrame_toGeneric
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y : Y) (c : C) (hc : i.base c ∈ P.chart y)
    (W : Y.Opens) (hW : W ≤ P.chart y)
    (hηW : i.base (genericPoint C) ∈ W) :
    let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
    toGenericStalk N c
      (N.presheaf.germ (i ⁻¹ᵁ P.chart y) c hc
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
          i P.associatedModuleSheaf (P.chart y)
          (P.associatedChartSectionsEquivAll y le_rfl 1))) =
      N.presheaf.germ (i ⁻¹ᵁ W) (genericPoint C) hηW
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
          i P.associatedModuleSheaf W
          (P.associatedChartSectionsEquivAll y hW 1)) := by
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  have hηchart : genericPoint C ∈ i ⁻¹ᵁ P.chart y := hW hηW
  have hframe : P.associatedModuleSheaf.presheaf.map (homOfLE hW).op
      (P.associatedChartSectionsEquivAll y le_rfl 1) =
      P.associatedChartSectionsEquivAll y hW 1 := by
    simpa using P.associatedChartSectionsEquivAll_restrict y (homOfLE hW)
      le_rfl (1 : Γ(Y, P.chart y))
  have hpull :=
    Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections_naturality
      i P.associatedModuleSheaf hW (P.associatedChartSectionsEquivAll y le_rfl 1)
  rw [hframe] at hpull
  change toGenericStalk N c
      (N.presheaf.germ (i ⁻¹ᵁ P.chart y) c hc
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
          i P.associatedModuleSheaf (P.chart y)
          (P.associatedChartSectionsEquivAll y le_rfl 1))) = _
  rw [toGenericStalk_germ (L := N) (W := i ⁻¹ᵁ P.chart y)
    (x := c) hc hηchart]
  rw [hpull]
  exact (N.presheaf.germ_res_apply
    (homOfLE (Scheme.Hom.preimage_mono i hW)) (genericPoint C) hηW _).symm

end Negativity
