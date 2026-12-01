import Negativity.DegreeAssociatedChartModule

/-! Naturality of the actual chartwise free-module equivalence for the
associated Cartier fractional-ideal sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.associatedChartSectionsEquiv_val
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y)
    {W : Y.Opens} [Nonempty W] (hW : W ≤ P.chart y)
    (a : Γ(Y, W)) :
    (P.associatedChartSectionsEquiv y hW a).1 =
      (P.chartSectionLinearEquiv y hW a).1 := by
  rfl

/-- The rank-one chart equivalences commute with restriction on nonempty
subopens. This is the component naturality required for a sheaf isomorphism. -/
theorem CartierPresentation.associatedChartSectionsEquiv_restrict
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y)
    {V W : Y.Opens} [Nonempty V] [Nonempty W]
    (j : V ⟶ W) (hW : W ≤ P.chart y) (a : Γ(Y, W)) :
    (P.associatedModuleSheaf).presheaf.map j.op
      (P.associatedChartSectionsEquiv y hW a) =
    P.associatedChartSectionsEquiv y (j.le.trans hW)
      (Y.presheaf.map j.op a) := by
  apply Subtype.ext
  change (meromorphicSheaf Y).presheaf.map j.op
      (P.chartSectionLinearEquiv y hW a).1 =
    (P.chartSectionLinearEquiv y (j.le.trans hW)
      (Y.presheaf.map j.op a)).1
  exact P.chartSectionLinearEquiv_restrict y j hW a

end Negativity
