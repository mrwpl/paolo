import Negativity.DegreeSemanticAmbientPullbackMeromorphicOrder
import Negativity.DegreeSemanticAmbientPullbackCoefficient

/-! At every codimension-one point, the project's signed Cartier
transition divisor is the genuine Stacks divisor of the meromorphic section
of the pulled associated sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.associatedDivisor_eq_pulledMeromorphicOrder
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
    ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
      AlgebraicCycle C ℚ) Z.genericPoint =
      (orderOfVanishingMeromorphic C N
        (P.pullbackAssociated_meromorphicFrame i y₀ h₀)
        (P.pullbackAssociated_meromorphicFrame_regular i y₀ h₀) Z : ℚ) := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  dsimp only
  obtain ⟨a, haUnit, haRat, horder⟩ :=
    P.exists_pullbackAssociated_meromorphic_order i y₀ h₀ Z W hW₀ hWy hηW
  let η := genericPoint C
  let y := i.base Z.genericPoint
  have hηy := P.generic_mem_chart_of_mem i Z.genericPoint y (P.mem_chart y)
  have hspec : IsPullbackRegularUnitValue i η
      (P.equation y / P.equation y₀)
      (regularGermImage i η W.1 hηW a) :=
    ⟨W.1, hηW, a, haUnit, haRat, rfl⟩
  let hu := P.transition y y₀ (i.base η) hηy h₀
  have hvalue := (existsUnique_pullbackRegularUnitValue i η hu).unique
    (pullbackRegularUnitAt_spec i η _ hu) hspec
  have hpull : regularGermImage i η W.1 hηW a =
      (P.transitionPullback i η y₀ y h₀ hηy)⁻¹ :=
    hvalue.symm.trans
      (P.associated_transition_pullback_eq_inverse i η y₀ y h₀ hηy)
  rw [P.associatedRationalSectionDivisorFrom_apply, horder, hpull]
  rfl

end Negativity
