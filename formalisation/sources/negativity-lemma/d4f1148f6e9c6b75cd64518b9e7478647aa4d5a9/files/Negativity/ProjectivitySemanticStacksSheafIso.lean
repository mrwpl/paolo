import Negativity.ProjectivitySemanticStacksGenericMapsTo

/-! A regular meromorphic section identifies an invertible sheaf with the
actual Cartier fractional-ideal sheaf of its Weil divisor on a normal scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
  Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

attribute [local instance] isQuasicoherent_of_isInvertible

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.nonempty_stacksSheafIso
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs)))) :
    Nonempty (P.associatedModuleSheaf ≅ L) := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  letI : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Y L
  letI : P.associatedModuleSheaf.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Y
      P.associatedModuleSheaf
  let T := P.genericStacksLinearEquiv L s hs
  obtain ⟨p, hp⟩ := exists_hom_of_mapsTo_stalkSpecializes Y L
    P.associatedModuleSheaf (isReflexive_of_isInvertible Y L) T.toLinearMap
    (P.genericStacks_mapsTo_codimOne L s hs)
  obtain ⟨q, hq⟩ := exists_hom_of_mapsTo_stalkSpecializes Y
    P.associatedModuleSheaf L
    (isReflexive_of_isInvertible Y P.associatedModuleSheaf) T.symm.toLinearMap
    (P.genericStacks_symm_mapsTo_codimOne L s hs)
  refine ⟨⟨p, q, hom_ext_of_genericStalk Y _ _ (fun m => ?_),
    hom_ext_of_genericStalk Y _ _ (fun m => ?_)⟩⟩
  · rw [stalkMapOfHom_comp_apply, hp, hq, stalkMapOfHom_id_apply]
    exact T.symm_apply_apply m
  · rw [stalkMapOfHom_comp_apply, hq, hp, stalkMapOfHom_id_apply]
    exact T.apply_symm_apply m

end Negativity
