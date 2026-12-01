import Negativity.DegreeSemanticCanonicalOne
import Negativity.ProjectivitySemanticStacksLocalRank
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral

/-!
The canonical rational section of an effective Cartier presentation is nonzero
as a section of its actual associated sheaf.
-/

noncomputable section
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.exists_nonzero_associatedCanonicalOne_of_regularEquations
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hreg : ∀ x : Y, P.equation x ∈ stalkRegularSubring Y x) :
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    ∃ s : Γ(P.associatedModuleSheaf, ⊤), s ≠ 0 ∧
      (s.1 : Γ(meromorphicSheaf Y, ⊤)) =
        meromorphicSectionOfValue Y ⊤ (1 : Y.functionField) := by
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  obtain ⟨s, hs⟩ := P.exists_associatedCanonicalOne_of_regularEquations hreg
  refine ⟨s, ?_, hs⟩
  intro hzero
  have hv : meromorphicSectionValue Y ⊤ (s.1 : Γ(meromorphicSheaf Y, ⊤)) = 1 := by
    rw [hs, meromorphicSectionValue_ofValue]
  rw [hzero] at hv
  change meromorphicSectionValue Y ⊤ (0 : Γ(meromorphicSheaf Y, ⊤)) = 1 at hv
  rw [meromorphicSectionValue_zero] at hv
  exact zero_ne_one hv

theorem CartierPresentation.exists_effectiveCanonicalZeroScheme_of_regularEquations
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hreg : ∀ x : Y, P.equation x ∈ stalkRegularSubring Y x) :
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    letI : SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    ∃ s : Γ(P.associatedModuleSheaf, ⊤), s ≠ 0 ∧
      Stacks.Divisors.IsEffectiveCartierDivisor
        (zeroScheme Y P.associatedModuleSheaf s) := by
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  letI : SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  obtain ⟨s, hs, -⟩ := P.exists_nonzero_associatedCanonicalOne_of_regularEquations hreg
  exact ⟨s, hs, isEffectiveCartierDivisor_zeroScheme_of_ne_zero
    P.associatedModuleSheaf s hs⟩

end Negativity
