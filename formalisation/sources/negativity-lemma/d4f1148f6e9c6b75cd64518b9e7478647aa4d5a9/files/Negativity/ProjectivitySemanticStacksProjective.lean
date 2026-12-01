import Negativity.TargetInterface
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleProperFiniteType.Basic
import StacksFrontier.AlgebraicGeometry.QuasiProjective.Basic

/-! The conventional projective-bundle definition supplies properness and a
genuinely relatively ample invertible module on the source, over any base. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Stacks projectivity yields exactly the line-bundle input for the remaining
Cartier-presentation semantic bridge. No ample-base hypothesis is used. -/
theorem stacksProjective_exists_relativelyAmpleInvertible
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    (f : Y ⟶ X) (hf : AlgebraicGeometry.IsProjective f) :
    IsProper f ∧
      ∃ L : Y.Modules, ∃ hL : AlgebraicGeometry.SheafOfModules.IsInvertible
        Y.presheaf Y.ringCatSheaf.2 L,
        letI : AlgebraicGeometry.SheafOfModules.IsInvertible
          Y.presheaf Y.ringCatSheaf.2 L := hL
        Stacks.RelativeAmple.IsRelativelyAmple f L := by
  exact ⟨hf.isProper, hf.isQuasiProjective.exists_isRelativelyAmple⟩

end Negativity
