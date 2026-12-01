import Negativity.DegreeSemanticAmbientPullbackLocalCoordinate
import Negativity.DegreeAssociatedTransition

/-! On an affine overlap, the actual generator-change unit of `O(D)` pulls
back to the local coordinate of the genuine pulled sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_affine_pulled_transition_coordinate
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ y : Y)
    (W : Y.affineOpens) (hW₀ : W.1 ≤ P.chart y₀)
    (hWy : W.1 ≤ P.chart y)
    (V : C.affineOpens) (hV : V.1 ≤ i ⁻¹ᵁ W.1)
    (hWne : Nonempty W.1) :
    letI : Nonempty W.1 := hWne
    let q := V.1.ι ≫ i
    let hpre : IsAffineOpen (q ⁻¹ᵁ W.1) :=
      affineSource_preimage_chart_isAffine i W.1 V hV
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    letI : P.associatedModuleSheaf.IsQuasicoherent :=
      isQuasicoherent_of_isInvertible P.associatedModuleSheaf
    ∃ a : Γ(Y, W.1), IsUnit a ∧
      Y.germToFunctionField W.1 a = P.equation y / P.equation y₀ ∧
      (P.chartSectionLinearEquiv y hWy a).1 =
        meromorphicSectionOfValue Y W.1 (P.equation y₀)⁻¹ ∧
      Stacks.Divisors.pullbackTrivialization q P.associatedModuleSheaf W.2 hpre
          (P.associatedChartSectionsEquivAll y hWy).symm
          (pullbackSectionHom q P.associatedModuleSheaf W.1 (q ⁻¹ᵁ W.1) le_rfl
            (P.associatedChartSectionsEquivAll y hWy a)) =
        q.appLE W.1 (q ⁻¹ᵁ W.1) le_rfl a := by
  letI : Nonempty W.1 := hWne
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  letI : P.associatedModuleSheaf.IsQuasicoherent :=
    isQuasicoherent_of_isInvertible P.associatedModuleSheaf
  obtain ⟨a, haUnit, haRat, haGen⟩ :=
    P.exists_associated_unit_transition y₀ y hW₀ hWy
  refine ⟨a, haUnit, haRat, haGen, ?_⟩
  exact P.pullbackAssociated_affineSource_coordinate i y W hWy V hV a

end Negativity
