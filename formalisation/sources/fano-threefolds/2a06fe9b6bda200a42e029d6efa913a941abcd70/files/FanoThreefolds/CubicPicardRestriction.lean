import FanoThreefolds.CubicInvariantsProposal
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceCocycle

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.SheafOfModules (IsInvertible pullbackPicardHom)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))

/-- Restriction takes the ambient class of each Serre twist to the corresponding
integer multiple of the actual restricted hyperplane class. -/
theorem pullback_twistPicardHom_eq_zsmul
    (hH : IsInvertible X.presheaf X.ringCatIsSheaf (restrictedTwist j 1)) (n : ℤ) :
    pullbackPicardHom j (Stacks.PicardUFD.twistPicardHom k 4 n) =
      n • X.picardClass (restrictedTwist j 1) hH := by
  let f := (pullbackPicardHom j).comp (Stacks.PicardUFD.twistPicardHom k 4)
  have h : f 1 = X.picardClass (restrictedTwist j 1) hH := by
    change pullbackPicardHom j (Stacks.PicardUFD.twistPicardHom k 4 1) = _
    exact Stacks.SheafOfModules.pullbackPicardHom_picardClass j _
      (Stacks.PicardUFD.isInvertible_twistingSheaf k 4 1)
  change f n = _
  calc
    f n = n • f 1 :=
      DFunLike.congr_fun ((zmultiplesHom X.picardGroup).apply_symm_apply f).symm n
    _ = _ := congrArg (n • ·) h

/-- The image of the geometric pullback from projective four-space is the subgroup
of integral multiples of the restricted hyperplane, for any morphism into that space. -/
theorem range_pullbackPicardHom_eq_range_restrictedHyperplane
    (hH : IsInvertible X.presheaf X.ringCatIsSheaf (restrictedTwist j 1)) :
    Set.range (pullbackPicardHom j) =
      Set.range (zmultiplesHom X.picardGroup (X.picardClass (restrictedTwist j 1) hH)) := by
  ext c
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨n, rfl⟩ := Stacks.PicardUFD.twistPicardHom_surjective_general k 4 b
    exact ⟨n, (pullback_twistPicardHom_eq_zsmul j hH n).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨Stacks.PicardUFD.twistPicardHom k 4 n, pullback_twistPicardHom_eq_zsmul j hH n⟩

/-- Integral hyperplane generation is equivalent to extending each Picard class
along the given map to projective space. -/
theorem surjective_restrictedHyperplane_iff_surjective_pullbackPicardHom
    (hH : IsInvertible X.presheaf X.ringCatIsSheaf (restrictedTwist j 1)) :
    Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass (restrictedTwist j 1) hH)) ↔
      Function.Surjective (pullbackPicardHom j) := by
  rw [← Set.range_eq_univ, ← Set.range_eq_univ,
    range_pullbackPicardHom_eq_range_restrictedHyperplane j hH]

end FanoThreefolds
