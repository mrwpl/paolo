import Negativity.DegreeAssociatedEmpty
import Negativity.DegreeSemanticAmbientPullbackInvertible
import StacksFrontier.AlgebraicGeometry.Divisors.PullbackTrivialization
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData

/-! On any affine preimage of a Cartier chart, the actual pulled associated
sheaf has the base-changed Cartier coordinate. This applies locally even when
the source curve lies inside the divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_chart_coordinate
    {Y T : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (q : T ⟶ Y) (y : Y)
    (W : Y.Opens) (hW : IsAffineOpen W)
    (hWC : W ≤ P.chart y)
    (hpre : IsAffineOpen (q ⁻¹ᵁ W))
    (a : Γ(Y, W)) :
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    letI : P.associatedModuleSheaf.IsQuasicoherent :=
      isQuasicoherent_of_isInvertible P.associatedModuleSheaf
    Stacks.Divisors.pullbackTrivialization q P.associatedModuleSheaf hW hpre
        (P.associatedChartSectionsEquivAll y hWC).symm
        (pullbackSectionHom q P.associatedModuleSheaf W (q ⁻¹ᵁ W) le_rfl
          (P.associatedChartSectionsEquivAll y hWC a)) =
      q.appLE W (q ⁻¹ᵁ W) le_rfl a := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  letI : P.associatedModuleSheaf.IsQuasicoherent :=
    isQuasicoherent_of_isInvertible P.associatedModuleSheaf
  have h := Stacks.Divisors.pullbackTrivialization_pullbackSectionHom
    q P.associatedModuleSheaf hW hpre
    (P.associatedChartSectionsEquivAll y hWC).symm
    (P.associatedChartSectionsEquivAll y hWC a)
  simpa only [LinearEquiv.symm_apply_apply] using h

end Negativity
