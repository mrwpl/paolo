import Negativity.ProjectivitySemanticStacksGenericCoordinate
import Negativity.ProjectivitySemanticStacksCodimLattice
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.SectionTransport

/-! The generic-stalk equivalence from an associated Cartier fractional-ideal
sheaf to the Stacks invertible sheaf whose meromorphic section defines it. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
  Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

attribute [local instance] isQuasicoherent_of_isInvertible

set_option backward.isDefEq.respectTransparency false in
def CartierPresentation.genericMeromorphicLinearEquiv
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    P.associatedModuleSheaf.presheaf.stalk (genericPoint Y) ≃ₗ[Y.functionField]
      (meromorphicSheaf Y).presheaf.stalk (genericPoint Y) := by
  let f := stalkLinearMap P.associatedModuleSheaf (meromorphicSheaf Y)
    P.meromorphicSheafSubmodule.ι (genericPoint Y)
  have hf : Function.Bijective f := by
    exact P.generic_inclusion_stalk_bijective
  exact LinearEquiv.ofBijective f hf

def CartierPresentation.genericRationalLinearEquiv
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    P.associatedModuleSheaf.presheaf.stalk (genericPoint Y) ≃ₗ[Y.functionField]
      Y.functionField :=
  P.genericMeromorphicLinearEquiv.trans
    (meromorphicGenericStalkLinearEquiv Y).symm

def stacksRegularMeromorphicGenericBasis
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s) :
    Y.functionField ≃ₗ[Y.functionField]
      L.presheaf.stalk (genericPoint Y) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Y.functionField
      (L.presheaf.stalk (genericPoint Y))
      (meromorphicGenericValue Y L s))
    (isStalkBasis_genericPoint_of_ne_zero Y L
      (meromorphicGenericValue_ne_zero Y L s hs))

def CartierPresentation.genericStacksLinearEquiv
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs)))) :
    P.associatedModuleSheaf.presheaf.stalk (genericPoint Y) ≃ₗ[Y.functionField]
      L.presheaf.stalk (genericPoint Y) :=
  P.genericRationalLinearEquiv.trans
    (stacksRegularMeromorphicGenericBasis L s hs)

end Negativity
