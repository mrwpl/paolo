import Negativity.DegreeSemanticCanonicalOne
import Negativity.ProjectivitySemanticStacksLocalRank
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties

/-!
The zero scheme of a section of the actual associated Cartier sheaf has the
expected local principal ideal in the project's chart coordinates.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.associatedChart_coordinate_rationalValue
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y)
    {W : Y.Opens} [Nonempty W] (hW : W ≤ P.chart y)
    (t : Γ(P.associatedModuleSheaf, W)) :
    Y.germToFunctionField W ((P.associatedChartSectionsEquivAll y hW).symm t) =
      meromorphicSectionValue Y W t.1 * P.equation y := by
  let a : Γ(Y, W) := (P.associatedChartSectionsEquivAll y hW).symm t
  have ht : (P.associatedChartSectionsEquiv y hW a).1 = t.1 := by
    have he : P.associatedChartSectionsEquivAll y hW a = t :=
      (P.associatedChartSectionsEquivAll y hW).apply_symm_apply t
    simpa only [associatedChartSectionsEquivAll, dite_eq_left
      (show Nonempty W from inferInstance)] using congrArg Subtype.val he
  have hv := congrArg (meromorphicSectionValue Y W) ht
  change meromorphicSectionValue Y W
      (a • meromorphicSectionOfValue Y W (P.equation y)⁻¹) =
      meromorphicSectionValue Y W t.1 at hv
  rw [meromorphicSectionValue_smul, meromorphicSectionValue_ofValue] at hv
  change Y.germToFunctionField W a = _
  calc
    Y.germToFunctionField W a =
        (Y.germToFunctionField W a * (P.equation y)⁻¹) * P.equation y := by
      rw [mul_assoc, inv_mul_cancel₀ (P.equation_ne_zero y), mul_one]
    _ = meromorphicSectionValue Y W t.1 * P.equation y := by rw [hv]

theorem CartierPresentation.associatedZeroScheme_ideal_chart
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y : Y) (W : Y.affineOpens) (hW : W.1 ≤ P.chart y)
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (a : Γ(Y, W.1))
    (ha : (P.associatedChartSectionsEquivAll y hW).symm
      (P.associatedModuleSheaf.presheaf.map (homOfLE le_top).op s) = a) :
    letI : SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    (zeroScheme Y P.associatedModuleSheaf s).ideal W =
      Ideal.span ({a} : Set Γ(Y, W.1)) := by
  letI : SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  exact zeroScheme_ideal_of_trivialization Y P.associatedModuleSheaf s W
    (P.associatedChartSectionsEquivAll y hW).symm a ha

theorem CartierPresentation.associatedCanonicalOne_chartCoordinate
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y : Y) (W : Y.affineOpens) [Nonempty W.1]
    (hW : W.1 ≤ P.chart y)
    [Nonempty (⊤ : Y.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue Y ⊤ s.1 = 1) :
    Y.germToFunctionField W.1
      ((P.associatedChartSectionsEquivAll y hW).symm
        (P.associatedModuleSheaf.presheaf.map
          (homOfLE (le_top : W.1 ≤ (⊤ : Y.Opens))).op s)) =
      P.equation y := by
  let t := P.associatedModuleSheaf.presheaf.map
    (homOfLE (le_top : W.1 ≤ (⊤ : Y.Opens))).op s
  have hres : (t.1 : Γ(meromorphicSheaf Y, W.1)) =
      (meromorphicSheaf Y).presheaf.map
        (homOfLE (le_top : W.1 ≤ (⊤ : Y.Opens))).op s.1 := rfl
  have hv : meromorphicSectionValue Y W.1 t.1 = 1 := by
    rw [hres]
    exact (meromorphicSectionValue_restrict Y
      (homOfLE (le_top : W.1 ≤ (⊤ : Y.Opens))) s.1).trans hs
  rw [P.associatedChart_coordinate_rationalValue y hW t]
  rw [hv, one_mul]

/-- The actual zero scheme of the canonical rational section has, on every
affine Cartier chart, a principal equation whose generic value is the chosen
Cartier equation. This applies even when the ambient curve is singular. -/
theorem CartierPresentation.associatedCanonicalZeroScheme_localEquation
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y : Y) (W : Y.affineOpens) [Nonempty W.1]
    (hW : W.1 ≤ P.chart y) [Nonempty (⊤ : Y.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue Y ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    ∃ a : Γ(Y, W.1),
      (zeroScheme Y P.associatedModuleSheaf s).ideal W =
          Ideal.span ({a} : Set Γ(Y, W.1)) ∧
      Y.germToFunctionField W.1 a = P.equation y := by
  letI : SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  let a : Γ(Y, W.1) :=
    (P.associatedChartSectionsEquivAll y hW).symm
      (P.associatedModuleSheaf.presheaf.map
        (homOfLE (le_top : W.1 ≤ (⊤ : Y.Opens))).op s)
  exact ⟨a, P.associatedZeroScheme_ideal_chart y W hW s a rfl,
    P.associatedCanonicalOne_chartCoordinate y W hW s hs⟩

end Negativity
