import FanoThreefolds.PanelGProjectiveSpaceGeometry
import FanoThreefolds.CubicPicardRestriction
import FanoThreefolds.CubicNumericalPicard

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelG

theorem projectiveThreeSpacePicard (k : Type u) [Field k]
    (h : Stacks.SheafOfModules.IsInvertible (DoubleSolidBase k).presheaf
      (DoubleSolidBase k).ringCatIsSheaf (doubleSolidTwist k 1)) :
    Function.Bijective (zmultiplesHom _ ((DoubleSolidBase k).picardClass _ h)) := by
  let f := Stacks.PicardUFD.twistPicardHom k 3
  have eqn : zmultiplesHom _ ((DoubleSolidBase k).picardClass _ h) = f :=
    (zmultiplesHom (DoubleSolidBase k).picardGroup).apply_symm_apply f
  rw [eqn]
  exact Stacks.PicardUFD.twistPicardHom_bijective_general k 3 (by decide)

end FanoThreefolds.PanelG
