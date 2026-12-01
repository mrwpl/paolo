import Negativity.ProjectivitySemanticStacksTensorIso

/-! The Cartier-power/tensor-power isomorphism remains an isomorphism on
each open inverse image used in the relative ampleness criterion. -/

noncomputable section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction

namespace Negativity

universe u

private instance stacksAmpleInvertible_of_algebraicGeometry_forRestrict
    {Y : Scheme.{u}} (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L] :
    Stacks.Ample.IsInvertibleModule Y L := by
  change AlgebraicGeometry.SheafOfModules.IsInvertible
    Y.sheaf.obj Y.ringCatSheaf.property L
  infer_instance

theorem CartierPresentation.nonempty_stacksTensorPowerRestrictIso
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))))
    (U : Y.Opens) (n : ℕ) :
    Nonempty (((modulePullback U.ι.toLRSHom.toShHom).obj
      ((P.nsmul (n + 1)).associatedModuleSheaf)) ≅
      Stacks.Ample.tensorPowModule U.toScheme
        ((modulePullback U.ι.toLRSHom.toShHom).obj L) ((n + 1 : ℕ) : ℤ)) := by
  obtain ⟨e⟩ := P.nonempty_stacksTensorPowerIso L s hs n
  exact ⟨(modulePullback U.ι.toLRSHom.toShHom).mapIso e ≪≫
    Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso U.ι L (n + 1)⟩

end Negativity
