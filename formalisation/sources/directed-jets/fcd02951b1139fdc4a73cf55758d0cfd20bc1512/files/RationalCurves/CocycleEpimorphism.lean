import RationalCurves.CocycleMorphism

/-! Local surjectivity gives an epimorphism of module sheaves. -/

open AlgebraicGeometry CategoryTheory Opposite Module
open scoped Classical
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {X : Scheme.{u}} {A B C : X.Opens} {J : Type v} {k r : ℕ} [NeZero k]
namespace WeightCocycle

variable {W : Weights k} {m s : ℕ} {U : Charts X J}
  {D : WeightCocycle U W r m} {E : WeightCocycle U W s m}

namespace Arrow
variable (f : Arrow D E)

theorem before_display (i : J) (a : A ≤ U.domain i) (p : D.system.obj (op A)) :
    E.display i a (f.before.app _ p) = f.linear i a (D.display i a p) := by
  let u : Good U A := ⟨i,a⟩
  exact (f.change i u.choose a u.choose_spec (D.read u p)).symm

theorem on_realize (i : J) (a : A ≤ U.domain i) (p : W.space Γ(X,A) r m) :
    f.hom.app A (D.realize i a p) = E.realize i a (f.linear i a p) := by
  refine (f.hom_unit ((D.display i a).symm p)).trans ?_
  refine congrArg (sheafUnit E.system A) ?_
  apply (E.display i a).injective
  refine (f.before_display i a _).trans ?_
  exact (congrArg (f.linear i a) ((D.display i a).apply_symm_apply p)).trans
    ((E.display i a).apply_symm_apply _).symm

theorem epi (surj : ∀ i {A} (a : A ≤ U.domain i), Function.Surjective (f.linear i a)) :
    Epi f.hom := by
  constructor
  intro Z g h eq
  apply Scheme.Modules.hom_ext
  intro A
  ext t
  let V := fun i : J => A ⊓ U.domain i
  have hc : A ≤ iSup V := by
    intro x hx
    obtain ⟨i,h⟩ := U.covers x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hx,h⟩
  let L : TopCat.Sheaf Ab X := ⟨_, Z.isSheaf⟩
  refine L.eq_of_locally_eq' V A (fun i => homOfLE inf_le_left) hc _ _ (fun i => ?_)
  have l : V i ≤ A := inf_le_left
  have a : V i ≤ U.domain i := inf_le_right
  have he := PresheafOfModules.naturality_apply g.val (homOfLE l).op t
  have hh := PresheafOfModules.naturality_apply h.val (homOfLE l).op t
  refine he.symm.trans (Eq.trans ?_ hh)
  obtain ⟨p,hp⟩ := (E.realize i a).surjective (E.sheaf.res l t)
  obtain ⟨z,rfl⟩ := surj i a p
  change g.app (V i) (E.sheaf.res l t) = h.app (V i) (E.sheaf.res l t)
  rw [← hp,← f.on_realize]
  exact congrArg (fun m : D.sheaf ⟶ Z => m.app (V i) (D.realize i a z)) eq

end Arrow
end WeightCocycle
end
end RationalCurves
