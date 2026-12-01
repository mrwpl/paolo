import Negativity.ProjectivitySemanticStacksLocalRank
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

/-! The actual associated Cartier module remains invertible after pullback
to any scheme, including a curve contained in the divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociatedModuleSheaf_stacksIsInvertible
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) :
    AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  exact Stacks.InvertiblePullback.isInvertible_pullback'
    i.toLRSHom.toShHom P.associatedModuleSheaf

end Negativity
