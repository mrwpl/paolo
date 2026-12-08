import FanoThreefolds.CubicProposal
import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineRestrictSections
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic
import StacksFrontier.AlgebraicGeometry.Reflexive.DoubleDual

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.ModuleLimits

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u

variable {X : Scheme.{u}} (F : X.Modules)

private def sliceValue {U : X.Opens} (t : Γ(dualSheaf F,U)) (V : X.Opens) (h : V ≤ U) :
    Γ(F,V) →ₗ[Γ(X,V)] Γ(X,V) :=
  (t.app (op (Over.mk (homOfLE h)))).hom

private theorem sliceValue_res {U : X.Opens} (t : Γ(dualSheaf F,U)) (V W : X.Opens)
    (h : V ≤ W) (i : W ≤ U) (x : Γ(F,W)) :
    sliceValue F t V (h.trans i) (F.presheaf.map (homOfLE h).op x) =
      X.presheaf.map (homOfLE h).op (sliceValue F t W i x) :=
  dualPairing_naturality F t
    (Over.homMk (homOfLE h) (Subsingleton.elim _ _) :
      (Over.mk (homOfLE (h.trans i)) : Over U) ⟶ Over.mk (homOfLE i)) x

/-- Evaluation identifies the actual local dual with the dual of sections over an
affine open. The identification is expressed by the sheaf's own pairing. -/
def affineDualByEvaluation (U : X.Opens) (hU : IsAffineOpen U) [F.IsQuasicoherent] :
    Γ(dualSheaf F,U) ≃ₗ[Γ(X,U)] Module.Dual Γ(X,U) Γ(F,U) := by
  let O : X.Modules := _root_.SheafOfModules.unit X.ringCatSheaf
  letI : O.IsQuasicoherent := Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  let e : Γ(dualSheaf F,U) →ₗ[Γ(X,U)] Module.Dual Γ(X,U) Γ(F,U) :=
    { toFun := fun t => (t.app (op (Over.mk (𝟙 U)))).hom
      map_add' := fun _ _ => LinearMap.ext fun _ => evalAt_add _ _ _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => evalAt_smul _ _ _ _ }
  refine LinearEquiv.ofBijective e ⟨?_,?_⟩
  · intro t s h
    have H := sectionFamily_ext_of_isAffineOpen (M := F) (N := O) hU
      (fun V i => sliceValue F t V i) (fun V i => sliceValue F s V i)
      (fun V i => (sliceValue F t V i).map_add) (fun V i => (sliceValue F t V i).map_smul)
      (sliceValue_res F t)
      (fun V i => (sliceValue F s V i).map_add) (fun V i => (sliceValue F s V i).map_smul)
      (sliceValue_res F s) (fun m => DFunLike.congr_fun h m)
    exact dualPairing_ext fun W m => H W.left (leOfHom W.hom) m
  · intro l
    obtain ⟨q,add,smul,res,top⟩ :=
      exists_sectionFamily_of_isAffineOpen (M := F) (N := O) hU l
    let t : Γ(dualSheaf F,U) :=
      { app := fun W => ModuleCat.homAddEquiv.symm
          { toFun := q W.unop.left (leOfHom W.unop.hom)
            map_add' := add _ _
            map_smul' := smul _ _ }
        naturality := by
          intro W W' g
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          exact res _ _ (leOfHom g.unop.left) (leOfHom W.unop.hom) x }
    exact ⟨t,LinearMap.ext top⟩

@[simp] theorem affineDualByEvaluation_apply (U : X.Opens) (hU : IsAffineOpen U)
    [F.IsQuasicoherent] (t : Γ(dualSheaf F,U)) (v : Γ(F,U)) :
    affineDualByEvaluation F U hU t v = evalAt F t v := rfl

end FanoThreefolds.PanelE.PointProjAtlas
