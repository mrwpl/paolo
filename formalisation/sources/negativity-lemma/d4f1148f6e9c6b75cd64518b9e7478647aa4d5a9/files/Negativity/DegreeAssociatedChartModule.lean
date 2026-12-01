import Negativity.DegreeAssociatedTransition

/-! Identifying the sections of the actual associated module sheaf on a
Cartier chart with the free module of rank one. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The chartwise equivalence already constructed for fractional-ideal
sections is precisely an equivalence for the actual associated sheaf. -/
def CartierPresentation.associatedChartSectionsEquiv
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y)
    {W : Y.Opens} [Nonempty W] (hW : W ≤ P.chart y) :
    Γ(Y, W) ≃ₗ[Γ(Y, W)] Γ(P.associatedModuleSheaf, W) := by
  classical
  have hobj : (P.meromorphicPresheafSubmodule).obj (.op W) =
      P.meromorphicSectionsSubmodule W := by
    change (if h : Nonempty W then
      letI := h
      P.meromorphicSectionsSubmodule W else ⊤) =
        P.meromorphicSectionsSubmodule W
    split_ifs
    rfl
  let N : Submodule Γ(Y, W) Γ(meromorphicSheaf Y, W) :=
    (P.meromorphicPresheafSubmodule).obj (.op W)
  change Γ(Y, W) ≃ₗ[Γ(Y, W)] ↥N
  let e : N ≃ₗ[Γ(Y, W)] P.meromorphicSectionsSubmodule W :=
    LinearEquiv.ofEq N (P.meromorphicSectionsSubmodule W) hobj
  exact (P.chartSectionLinearEquiv y hW).trans e.symm

end Negativity
