import Negativity.DegreeSemanticAmbientPullbackChart
import Negativity.DegreeSemanticAmbientPullbackAffineOpen
import Negativity.DegreeSemanticAmbientPullbackComposition

/-! On every affine source neighborhood mapped into an affine Cartier chart,
the actual pulled associated sheaf has the base-changed local coordinate. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_affineSource_coordinate
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y : Y)
    (W : Y.affineOpens) (hWC : W.1 ≤ P.chart y)
    (V : C.affineOpens) (hV : V.1 ≤ i ⁻¹ᵁ W.1)
    (a : Γ(Y, W.1)) :
    let q := V.1.ι ≫ i
    let hpre : IsAffineOpen (q ⁻¹ᵁ W.1) :=
      affineSource_preimage_chart_isAffine i W.1 V hV
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    letI : P.associatedModuleSheaf.IsQuasicoherent :=
      isQuasicoherent_of_isInvertible P.associatedModuleSheaf
    Stacks.Divisors.pullbackTrivialization q P.associatedModuleSheaf W.2 hpre
        (P.associatedChartSectionsEquivAll y hWC).symm
        (pullbackSectionHom q P.associatedModuleSheaf W.1 (q ⁻¹ᵁ W.1) le_rfl
          (P.associatedChartSectionsEquivAll y hWC a)) =
      q.appLE W.1 (q ⁻¹ᵁ W.1) le_rfl a := by
  exact P.pullbackAssociated_chart_coordinate
    (V.1.ι ≫ i) y W.1 W.2 hWC
    (affineSource_preimage_chart_isAffine i W.1 V hV) a

end Negativity
