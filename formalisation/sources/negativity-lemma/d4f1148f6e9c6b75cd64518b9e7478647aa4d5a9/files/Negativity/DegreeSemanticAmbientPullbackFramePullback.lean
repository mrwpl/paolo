import Negativity.DegreeSemanticAmbientPullbackFrameRelation
import Negativity.DegreeSemanticAmbientPullbackChart

/-! The Cartier frame relation holds in the actual pulled module sheaf
for an arbitrary morphism, even if its image is contained in support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_frame_relation_on_overlap
    {Y T : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (q : T ⟶ Y) (y₀ y : Y) (W : Y.affineOpens)
    (hW₀ : W.1 ≤ P.chart y₀) (hWy : W.1 ≤ P.chart y)
    [Nonempty W.1] :
    ∃ a : Γ(Y, W.1), IsUnit a ∧
      Y.germToFunctionField W.1 a = P.equation y / P.equation y₀ ∧
      (q.appLE W.1 (q ⁻¹ᵁ W.1) le_rfl a) •
        pullbackSectionHom q P.associatedModuleSheaf W.1 (q ⁻¹ᵁ W.1) le_rfl
          (P.associatedChartSectionsEquivAll y hWy 1) =
        pullbackSectionHom q P.associatedModuleSheaf W.1 (q ⁻¹ᵁ W.1) le_rfl
          (P.associatedChartSectionsEquivAll y₀ hW₀ 1) := by
  obtain ⟨a, haUnit, haRat, hFrame⟩ :=
    P.associated_frame_relation_on_overlap y₀ y W hW₀ hWy
  refine ⟨a, haUnit, haRat, ?_⟩
  rw [← pullbackSectionHom_smul]
  rw [← (P.associatedChartSectionsEquivAll y hWy).map_smul]
  simp only [smul_eq_mul, mul_one, hFrame]

end Negativity
