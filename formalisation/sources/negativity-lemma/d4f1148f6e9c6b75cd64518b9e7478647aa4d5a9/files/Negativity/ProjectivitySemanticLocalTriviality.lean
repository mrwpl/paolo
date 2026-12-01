import Negativity.DegreeAssociatedEmpty

/-! A locally rank-one module sheaf, expressed by actual module
equivalences on every subopen of a chart, natural under restriction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- An honest local trivialization of a module sheaf by the structure
sheaf: at each point, there are natural rank-one free-module equivalences
on all subopens of one neighborhood. -/
def IsLocallyRankOneModuleSheaf {Y : Scheme.{u}} (M : Y.Modules) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    ∃ e : ∀ (W : Y.Opens), W ≤ U →
        Γ(Y, W) ≃ₗ[Γ(Y, W)] Γ(M, W),
      ∀ (V W : Y.Opens) (j : V ⟶ W) (hW : W ≤ U) (a : Γ(Y, W)),
        M.presheaf.map j.op (e W hW a) =
          e V (j.le.trans hW) (Y.presheaf.map j.op a)

theorem CartierPresentation.associatedModuleSheaf_isLocallyRankOne
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    IsLocallyRankOneModuleSheaf P.associatedModuleSheaf := by
  intro y
  refine ⟨P.chart y, P.mem_chart y, fun W hW =>
    P.associatedChartSectionsEquivAll y hW, ?_⟩
  intro V W j hW a
  exact P.associatedChartSectionsEquivAll_restrict y j hW a

end Negativity
