import Negativity.DegreeAssociatedChartNaturality

/-! The empty-open component of a local trivialization of the actual
associated Cartier module sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem meromorphicSheaf_empty_subsingleton
    (Y : Scheme.{u}) [IsIntegral Y] :
    Subsingleton Γ(meromorphicSheaf Y, ⊥) := by
  rw [meromorphicSheaf_sections Y ⊥]
  change Subsingleton Γ(Spec Y.functionField, ⊥)
  infer_instance

theorem CartierPresentation.associatedModuleSheaf_empty_subsingleton
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    Subsingleton Γ(P.associatedModuleSheaf, ⊥) := by
  letI : Subsingleton Γ(meromorphicSheaf Y, ⊥) :=
    meromorphicSheaf_empty_subsingleton Y
  haveI : Subsingleton ↑((meromorphicSheaf Y).val.obj
      (.op (⊥ : Y.Opens))) := by
    change Subsingleton Γ(meromorphicSheaf Y, ⊥)
    exact meromorphicSheaf_empty_subsingleton Y
  change Subsingleton
    ↥((P.meromorphicPresheafSubmodule).obj (.op (⊥ : Y.Opens)))
  constructor
  intro s t
  apply Subtype.ext
  exact Subsingleton.elim _ _

/-- The empty-open component of the free rank-one equivalence. -/
def CartierPresentation.associatedEmptySectionsEquiv
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    Γ(Y, ⊥) ≃ₗ[Γ(Y, ⊥)] Γ(P.associatedModuleSheaf, ⊥) := by
  letI : Subsingleton Γ(P.associatedModuleSheaf, ⊥) :=
    P.associatedModuleSheaf_empty_subsingleton
  exact LinearEquiv.ofSubsingleton _ _

/-- The associated sheaf is free of rank one on every subopen of a Cartier
chart, including the empty open. -/
def CartierPresentation.associatedChartSectionsEquivAll
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y)
    {W : Y.Opens} (hW : W ≤ P.chart y) :
    Γ(Y, W) ≃ₗ[Γ(Y, W)] Γ(P.associatedModuleSheaf, W) := by
  by_cases hne : Nonempty W
  · letI : Nonempty W := hne
    exact P.associatedChartSectionsEquiv y hW
  · have hbot : W = ⊥ := by
      apply le_antisymm
      · intro x hx
        exact False.elim (hne ⟨⟨x, hx⟩⟩)
      · exact bot_le
    subst W
    exact P.associatedEmptySectionsEquiv

/-- The local rank-one equivalences on all subopens of a Cartier chart
commute with restriction, including restrictions into the empty open. -/
theorem CartierPresentation.associatedChartSectionsEquivAll_restrict
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y)
    {V W : Y.Opens} (j : V ⟶ W) (hW : W ≤ P.chart y)
    (a : Γ(Y, W)) :
    (P.associatedModuleSheaf).presheaf.map j.op
      (P.associatedChartSectionsEquivAll y hW a) =
    P.associatedChartSectionsEquivAll y (j.le.trans hW)
      (Y.presheaf.map j.op a) := by
  by_cases hV : Nonempty V
  · have hWne : Nonempty W := by
      obtain ⟨v⟩ := hV
      exact ⟨⟨v.1, j.le v.2⟩⟩
    letI : Nonempty V := hV
    letI : Nonempty W := hWne
    simpa only [associatedChartSectionsEquivAll, dite_eq_left hV,
      dite_eq_left hWne] using
      P.associatedChartSectionsEquiv_restrict y j hW a
  · have hbot : V = ⊥ := by
      apply le_antisymm
      · intro x hx
        exact False.elim (hV ⟨⟨x, hx⟩⟩)
      · exact bot_le
    subst V
    letI : Subsingleton Γ(P.associatedModuleSheaf, ⊥) :=
      P.associatedModuleSheaf_empty_subsingleton
    exact Subsingleton.elim _ _

end Negativity
