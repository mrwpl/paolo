import Negativity.ProjectivitySemanticStacksTensorIso

/-! Stacks relative ampleness transports across the actual sheaf isomorphism
between an invertible module and the Cartier sheaf of its meromorphic divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private instance stacksAmpleInvertible_of_algebraicGeometry_forAmple
    {Y : Scheme.{u}} (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L] :
    Stacks.Ample.IsInvertibleModule Y L := by
  change AlgebraicGeometry.SheafOfModules.IsInvertible
    Y.sheaf.obj Y.ringCatSheaf.property L
  infer_instance

private instance associatedAmpleInvertible
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    Stacks.Ample.IsInvertibleModule Y P.associatedModuleSheaf := by
  change AlgebraicGeometry.SheafOfModules.IsInvertible
    Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf
  exact P.associatedModuleSheaf_stacksIsInvertible

theorem CartierPresentation.stacksRelativelyAmple_associated_iff
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs)))) :
    Stacks.RelativeAmple.IsRelativelyAmple f L ↔
      Stacks.RelativeAmple.IsRelativelyAmple f P.associatedModuleSheaf := by
  obtain ⟨e⟩ := P.nonempty_stacksSheafIso L s hs
  exact (Stacks.RelativeVeryAmple.isRelativelyAmple_congr f
    P.associatedModuleSheaf L e).symm

end Negativity
