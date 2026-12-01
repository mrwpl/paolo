import Negativity.DegreeSemanticAmbientPullbackNewWeilOrder
import Negativity.DegreeSemanticAmbientPullbackDivisorCoefficient

/-! The project's signed Cartier divisor coefficient equals the
Chow/Riemann–Roch Stacks Weil divisor of the genuine pulled sheaf frame. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.associatedDivisor_eq_newPulledMeromorphicCoefficient
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (Z : AlgebraicGeometry.PrimeDivisor C)
    (W : Y.affineOpens)
    (hW₀ : W.1 ≤ P.chart y₀)
    (hWy : W.1 ≤ P.chart (i.base Z.genericPoint))
    (hηW : i.base (genericPoint C) ∈ W.1) :
    let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
    ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
      AlgebraicCycle C ℚ) Z.genericPoint =
      ((weilDivisorOfMeromorphicSection
        (fun x => isTrivializedNear_of_isInvertible N x)
        (P.pullbackAssociated_genericFrame i y₀ h₀)).val (oldPrimeToNew Z) : ℚ) := by
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  dsimp only
  obtain ⟨a, haUnit, haRat, hnew⟩ :=
    P.exists_pullbackAssociated_newWeil_order i y₀ h₀ Z W hW₀ hWy hηW
  obtain ⟨b, hbUnit, hbRat, hold⟩ :=
    P.exists_pullbackAssociated_meromorphic_order i y₀ h₀ Z W hW₀ hWy hηW
  have hab : regularGermImage i (genericPoint C) W.1 hηW a =
      regularGermImage i (genericPoint C) W.1 hηW b :=
    regularGermImage_eq_of_sameRational i (genericPoint C)
      W.1 W.1 hηW hηW a b (haRat.trans hbRat.symm)
  have hproj := P.associatedDivisor_eq_pulledMeromorphicOrder
    i y₀ h₀ Z W hW₀ hWy hηW
  calc
    ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
      AlgebraicCycle C ℚ) Z.genericPoint =
        (orderOfVanishingMeromorphic C N
          (P.pullbackAssociated_meromorphicFrame i y₀ h₀)
          (P.pullbackAssociated_meromorphicFrame_regular i y₀ h₀) Z : ℚ) := hproj
    _ = (C.ord (regularGermImage i (genericPoint C) W.1 hηW b)
        Z.genericPoint : ℚ) := by rw [hold]
    _ = (C.ord (regularGermImage i (genericPoint C) W.1 hηW a)
        Z.genericPoint : ℚ) := by rw [hab]
    _ = ((weilDivisorOfMeromorphicSection
        (fun x => isTrivializedNear_of_isInvertible N x)
        (P.pullbackAssociated_genericFrame i y₀ h₀)).val (oldPrimeToNew Z) : ℚ) := by
      rw [hnew]

end Negativity
