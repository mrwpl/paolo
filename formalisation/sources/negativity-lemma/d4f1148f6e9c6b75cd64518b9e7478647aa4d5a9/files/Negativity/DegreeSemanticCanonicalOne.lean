import Negativity.DegreeAssociatedChartModule
import Negativity.NegativityReductionLocalEffective

/-!
The constant rational function one is a genuine global section of the
associated Cartier module whenever the local Cartier equations are regular.
For an effective Cartier presentation on a normal scheme this regularity
follows from the proved codimension-one Hartogs theorem.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.canonicalOne_mem_of_regularEquations
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hreg : ∀ x : Y, P.equation x ∈ stalkRegularSubring Y x) :
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    meromorphicSectionOfValue Y ⊤ (1 : Y.functionField) ∈
      P.meromorphicSectionsSubmodule ⊤ := by
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  intro x _
  change meromorphicSectionValue Y ⊤
      (meromorphicSectionOfValue Y ⊤ (1 : Y.functionField)) *
        P.equation x ∈ stalkRegularSubring Y x
  rw [meromorphicSectionValue_ofValue, one_mul]
  exact hreg x

theorem CartierPresentation.exists_associatedCanonicalOne_of_regularEquations
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hreg : ∀ x : Y, P.equation x ∈ stalkRegularSubring Y x) :
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    ∃ s : Γ(P.associatedModuleSheaf, ⊤),
      (s.1 : Γ(meromorphicSheaf Y, ⊤)) =
        meromorphicSectionOfValue Y ⊤ (1 : Y.functionField) := by
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  classical
  have hs := P.canonicalOne_mem_of_regularEquations hreg
  have hobj : (P.meromorphicPresheafSubmodule).obj (.op (⊤ : Y.Opens)) =
      P.meromorphicSectionsSubmodule ⊤ := by
    change (if h : Nonempty (⊤ : Y.Opens) then
      letI := h
      P.meromorphicSectionsSubmodule ⊤ else ⊤) =
        P.meromorphicSectionsSubmodule ⊤
    split_ifs
    rfl
  refine ⟨⟨meromorphicSectionOfValue Y ⊤ (1 : Y.functionField), ?_⟩, rfl⟩
  change meromorphicSectionOfValue Y ⊤ (1 : Y.functionField) ∈
    (P.meromorphicPresheafSubmodule).obj (.op (⊤ : Y.Opens))
  rw [hobj]
  exact hs

theorem CartierPresentation.canonicalOne_mem_of_effective_normal
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hnormal : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (hD : Effective D) :
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    meromorphicSectionOfValue Y ⊤ (1 : Y.functionField) ∈
      P.meromorphicSectionsSubmodule ⊤ := by
  apply P.canonicalOne_mem_of_regularEquations
  intro x
  exact P.equation_mem_stalkRegularSubring_of_effective_on_open
    hnormal ⊤ (fun w _ => hD w) x x (P.mem_chart x) trivial

end Negativity
