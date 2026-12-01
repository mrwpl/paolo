import Negativity.ProjectivitySemanticStacksAffineCriterion
import Negativity.ProjectivitySemanticStacksProjective
import Negativity.ProjectivitySemanticStacksCartier
import Negativity.ProjectivitySemanticStacksNormal
import Negativity.ProjectivitySemanticCartier

/-! Conventional Stacks projectivity supplies the exact project-local
projectivity class on normal varieties over arbitrary fields. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A closed immersion into a projective bundle over the base yields the
project's proper and relatively ample Cartier-divisor interface. -/
theorem stacksProjective_isProjectiveMorphism
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    (f : Y ⟶ X) (hf : AlgebraicGeometry.IsProjective f) :
    IsProjectiveMorphism f := by
  classical
  letI : AlgebraicGeometry.IsNormal Y := normalVariety_isNormal_stacks sY
  obtain ⟨hproper, L, hLI, hL⟩ :=
    stacksProjective_exists_relativelyAmpleInvertible sY f hf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L := by
    change AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.presheaf Y.ringCatSheaf.2 L
    exact hLI
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral Y L
  let A : QWeilDivisor Y := stacksWeilToQWeil
    (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))
  have hA : IsCartier A := stacksMeromorphicDivisor_isCartier L s hs
  obtain ⟨P⟩ := hA.exists_CartierPresentation_of_normal
    (IsNormalVariety.integrallyClosed_stalk sY)
  have hAssoc : IsRelativelyAmpleAssociatedSheaf f P :=
    P.stacksRelativelyAmple_implies_associatedAffineCover f L s hs hL
  have hamp : IsRelativelyAmpleCartier f A :=
    (P.isRelativelyAmpleCartier_iff_associatedSheaf
      (IsNormalVariety.integrallyClosed_stalk sY) f).mpr hAssoc
  exact { toIsProper := hproper, exists_ample_cartier := ⟨A, hA, hamp⟩ }

end Negativity
