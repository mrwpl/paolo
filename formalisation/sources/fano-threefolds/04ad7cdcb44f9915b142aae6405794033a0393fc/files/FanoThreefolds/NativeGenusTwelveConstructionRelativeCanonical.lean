import FanoThreefolds.NativeGenusTwelveConstructionGeometry
import FanoThreefolds.ClaudeDeformationInvariantsUnit07

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass
  isInvertible_iff_algebraicGeometry)
open FanoThreefolds.PanelE.GenusTen.Adjoint (twistHom twistHom_apply)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible

variable {Y S X : Scheme.{u}} (f : Y ⟶ S) [SmoothOfRelativeDimension 3 f]
    (L : Y.Modules) [lineInv : Stacks.Ample.IsInvertibleModule Y L]

def adjointClass : Y.picardGroup :=
  Y.picardClass (Scheme.Hom.relativeDifferentialForms f 3)
    ((isInvertible_iff_algebraicGeometry _ _ _).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms f 3)) +
  Y.picardClass L ((isInvertible_iff_algebraicGeometry Y.presheaf Y.ringCatIsSheaf L).2 lineInv)

variable {k : Type u} [Field k] {a : X ⟶ Y} {s : X ⟶ Spec (.of k)}
    {p : Spec (.of k) ⟶ S}

/-- On a marked fibre, the relative top forms restrict to the actual
canonical sheaf, and the family polarization has the given Plücker class. -/
theorem adjoint_zero_iff (sq : IsPullback a s f p)
    (j : X ⟶ Plane k) (pol : (Scheme.Modules.pullback a).obj L ≅ cutTwist j 1) :
    pullbackPicardHom a (adjointClass f L) = 0 ↔
      Nonempty (canonicalBundle s ≅ cutTwist j (-1)) := by
  let W := Scheme.Hom.relativeDifferentialForms f 3
  let hW := (isInvertible_iff_algebraicGeometry _ _ W).2
    (Stacks.Discriminant.isInvertible_relativeDifferentialForms f 3)
  let hL := (isInvertible_iff_algebraicGeometry Y.presheaf Y.ringCatIsSheaf L).2 lineInv
  let pa := Scheme.Modules.pullback a
  let iW : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (pa.obj W) :=
    Stacks.RingedSpace.modulePullback_isInvertible_of a.toLRSHom.toShHom W hW
  let iL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (pa.obj L) :=
    Stacks.RingedSpace.modulePullback_isInvertible_of a.toLRSHom.toShHom L hL
  let hT (n : ℤ) := (isInvertible_iff_algebraicGeometry _ _ _).2 (cutTwistInvertible j n)
  let top : pa.obj W ≅ canonicalBundle s :=
    @asIso _ _ _ _ (Scheme.Hom.relativeDifferentialFormsMap a f s p sq.w 3)
      (Scheme.Hom.isIso_relativeDifferentialFormsMap_of_isPullback _ _ _ _ sq 3)
  have polClass : pullbackPicardHom a (Y.picardClass L hL) = twistHom j 1 :=
    (pullbackPicardHom_picardClass a L hL).trans
      (((X.picardClass_eq_iff _ _ iL (hT 1)).2 ⟨pol⟩).trans (twistHom_apply j 1).symm)
  have topClass : pullbackPicardHom a (Y.picardClass W hW) = X.picardClass (pa.obj W) iW :=
    pullbackPicardHom_picardClass a W hW
  change pullbackPicardHom a (Y.picardClass W hW + Y.picardClass L hL) = 0 ↔ _
  rw [map_add,polClass,topClass,add_eq_zero_iff_eq_neg,← map_neg,twistHom_apply,
    X.picardClass_eq_iff]
  exact ⟨fun ⟨e⟩ => ⟨top.symm ≪≫ e⟩,fun ⟨e⟩ => ⟨top ≪≫ e⟩⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Family
