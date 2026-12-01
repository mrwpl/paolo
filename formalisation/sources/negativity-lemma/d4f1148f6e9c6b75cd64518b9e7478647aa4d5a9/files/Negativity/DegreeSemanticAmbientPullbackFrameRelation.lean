import Negativity.DegreeSemanticAmbientPullbackTransitionCoordinate

/-! The generator-change unit identifies the two actual associated-sheaf
frames on an affine overlap, and the equality persists after pullback. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.associated_frame_relation_on_overlap
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y₀ y : Y) (W : Y.affineOpens)
    (hW₀ : W.1 ≤ P.chart y₀) (hWy : W.1 ≤ P.chart y)
    [Nonempty W.1] :
    ∃ a : Γ(Y, W.1), IsUnit a ∧
      Y.germToFunctionField W.1 a = P.equation y / P.equation y₀ ∧
      P.associatedChartSectionsEquivAll y hWy a =
        P.associatedChartSectionsEquivAll y₀ hW₀ 1 := by
  obtain ⟨a, haUnit, haRat, ha⟩ :=
    P.exists_associated_unit_transition y₀ y hW₀ hWy
  refine ⟨a, haUnit, haRat, ?_⟩
  apply Subtype.ext
  simp only [CartierPresentation.associatedChartSectionsEquivAll,
    dite_eq_left (inferInstance : Nonempty W.1)]
  change (P.chartSectionLinearEquiv y hWy a).1 =
    (P.chartSectionLinearEquiv y₀ hW₀ 1).1
  rw [ha]
  change meromorphicSectionOfValue Y W.1 (P.equation y₀)⁻¹ =
    (1 : Γ(Y, W.1)) • meromorphicSectionOfValue Y W.1 (P.equation y₀)⁻¹
  rw [one_smul]

end Negativity
