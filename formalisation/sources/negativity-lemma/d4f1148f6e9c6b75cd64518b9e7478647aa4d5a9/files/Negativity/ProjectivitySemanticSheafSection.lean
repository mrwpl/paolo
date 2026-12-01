import Negativity.ProjectivitySemanticCartierSection
import Negativity.DegreeAssociatedChartModule

/-! The relative-ampleness order inequality gives a genuine global
section of the associated module sheaf O(nA) over the indicated open. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.meromorphicSectionOfValue_mem_nsmulSubmodule
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {A : QWeilDivisor Y} (P : CartierPresentation A)
    (n : ℕ) (g : Y.functionField) (hg : g ≠ 0)
    (W : Y.Opens) [Nonempty W]
    (hsection : ∀ z : Y, z ∈ W → 0 ≤ sectionOrder A n g z) :
    meromorphicSectionOfValue Y W g ∈
      (P.nsmul n).meromorphicSectionsSubmodule W := by
  intro y hyW
  simp only [meromorphicSectionValue_ofValue]
  change g * (P.equation y) ^ n ∈ stalkRegularSubring Y y
  exact P.regular_coefficient_of_sectionOrder_nonneg
    hnormal n g hg W y hyW hsection

theorem CartierPresentation.exists_associatedSheaf_section_of_sectionOrder_nonneg
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {A : QWeilDivisor Y} (P : CartierPresentation A)
    (n : ℕ) (g : Y.functionField) (hg : g ≠ 0)
    (W : Y.Opens) [Nonempty W]
    (hsection : ∀ z : Y, z ∈ W → 0 ≤ sectionOrder A n g z) :
    ∃ s : Γ((P.nsmul n).associatedModuleSheaf, W),
      meromorphicSectionValue Y W
        s.1 = g := by
  let m : Γ(meromorphicSheaf Y, W) := meromorphicSectionOfValue Y W g
  have hm : m ∈ (P.nsmul n).meromorphicSectionsSubmodule W :=
    P.meromorphicSectionOfValue_mem_nsmulSubmodule hnormal n g hg W hsection
  have hm' : m ∈ ((P.nsmul n).meromorphicPresheafSubmodule).obj (.op W) := by
    classical
    change m ∈ (if h : Nonempty W then
      letI := h
      (P.nsmul n).meromorphicSectionsSubmodule W else ⊤)
    split_ifs
    exact hm
  exact ⟨⟨m, hm'⟩, meromorphicSectionValue_ofValue Y W g⟩

end Negativity
