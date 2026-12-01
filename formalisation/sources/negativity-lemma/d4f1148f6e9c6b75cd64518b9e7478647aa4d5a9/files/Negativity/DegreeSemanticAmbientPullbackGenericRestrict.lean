import Negativity.DegreeSemanticAmbientPullbackGenericFrame

/-! The distinguished pulled generic frame can be represented on every
smaller overlap inside its reference Cartier chart. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_genericFrame_restrict
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (W : Y.Opens) (hW : W ≤ P.chart y₀)
    (hηW : i.base (genericPoint C) ∈ W) :
    P.pullbackAssociated_genericFrame i y₀ h₀ =
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf).presheaf.germ
        (i ⁻¹ᵁ W) (genericPoint C) hηW
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
          i P.associatedModuleSheaf W
          (P.associatedChartSectionsEquivAll y₀ hW 1)) := by
  let F := P.associatedModuleSheaf
  let N := (Scheme.Modules.pullback i).obj F
  have hframe : F.presheaf.map (homOfLE hW).op
      (P.associatedChartSectionsEquivAll y₀ le_rfl 1) =
      P.associatedChartSectionsEquivAll y₀ hW 1 := by
    simpa using P.associatedChartSectionsEquivAll_restrict y₀
      (homOfLE hW) le_rfl (1 : Γ(Y, P.chart y₀))
  have hpull :=
    Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections_naturality
      i F hW (P.associatedChartSectionsEquivAll y₀ le_rfl 1)
  rw [hframe] at hpull
  change N.presheaf.germ (i ⁻¹ᵁ P.chart y₀) (genericPoint C) h₀
      (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections i F
        (P.chart y₀) (P.associatedChartSectionsEquivAll y₀ le_rfl 1)) =
    N.presheaf.germ (i ⁻¹ᵁ W) (genericPoint C) hηW
      (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections i F W
        (P.associatedChartSectionsEquivAll y₀ hW 1))
  rw [hpull]
  exact (N.presheaf.germ_res_apply
    (homOfLE (Scheme.Hom.preimage_mono i hW)) (genericPoint C) hηW _).symm

end Negativity
