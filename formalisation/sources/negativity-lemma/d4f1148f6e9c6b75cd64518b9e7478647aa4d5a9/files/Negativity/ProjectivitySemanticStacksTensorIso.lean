import Negativity.ProjectivitySemanticStacksTensorCycle
import Negativity.DegreeCartierPowers

/-! The associated Cartier fractional-ideal sheaf of a positive multiple
is isomorphic to the genuine corresponding Stacks tensor power. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private instance stacksAmpleInvertible_of_algebraicGeometry_forTensorIso
    {Y : Scheme.{u}} (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L] :
    Stacks.Ample.IsInvertibleModule Y L := by
  change AlgebraicGeometry.SheafOfModules.IsInvertible
    Y.sheaf.obj Y.ringCatSheaf.property L
  infer_instance

private theorem CartierPresentation.associatedModuleSheaf_cast
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D E : QWeilDivisor Y} (h : D = E) (P : CartierPresentation D) :
    (h ▸ P).associatedModuleSheaf = P.associatedModuleSheaf := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.nonempty_stacksTensorPowerIso
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))))
    (n : ℕ) :
    Nonempty ((P.nsmul (n + 1)).associatedModuleSheaf ≅
      Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)) := by
  classical
  let M := Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property M := by
    change Stacks.Ample.IsInvertibleModule Y M
    infer_instance
  let d := stacksTensorPowerRegularDivisorSection L s hs n
  let t := d.1
  let ht := Classical.choose d.2
  have hdiv := Classical.choose_spec d.2
  have hcycle : stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y M t ht)) =
      (n + 1) • stacksWeilToQWeil
        (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs)) := by
    rw [hdiv, stacksWeilToQWeil_oldWeilToNew_nsmul]
  let Pn : CartierPresentation
      (stacksWeilToQWeil (oldWeilToNew
        (weilDivisorOfMeromorphicSection Y M t ht))) :=
    hcycle.symm ▸ P.nsmul (n + 1)
  have heq : Pn.associatedModuleSheaf = (P.nsmul (n + 1)).associatedModuleSheaf :=
    (P.nsmul (n + 1)).associatedModuleSheaf_cast hcycle.symm
  rw [← heq]
  exact Pn.nonempty_stacksSheafIso M t ht

end Negativity
