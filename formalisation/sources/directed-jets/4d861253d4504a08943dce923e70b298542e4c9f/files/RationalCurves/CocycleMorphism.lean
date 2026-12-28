import RationalCurves.JetWeightSheaf

/-! Morphisms of the glued weight modules, defined chartwise on a
common cover. -/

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

structure Arrow (D : WeightCocycle U W r m) (E : WeightCocycle U W s m) where
  linear : ∀ i {A}, A ≤ U.domain i → W.space Γ(X,A) r m →ₗ[Γ(X,A)] W.space Γ(X,A) s m
  change : ∀ i j {A} (a : A ≤ U.domain i) (b : A ≤ U.domain j) p,
    linear i a (D.act i j a b p) = E.act i j a b (linear j b p)
  res : ∀ i {A B} (a : A ≤ U.domain i) (h : B ≤ A) p,
    linear i (h.trans a) (W.restrictPolynomial (restriction h) m r p) =
      W.restrictPolynomial (restriction h) m s (linear i a p)

namespace Arrow
variable (f : Arrow D E)

def onValues (A : X.Opens) : Value U W r m A →ₗ[Γ(X,A)] Value U W s m A where
  toFun v u := f.linear u.down.choose u.down.choose_spec (v u)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a v := funext fun u => (f.linear u.down.choose u.down.choose_spec).map_smul a (v u)

theorem onValues_res (h : B ≤ A) (p : Value U W r m A) :
    f.onValues B (D.res h p) = E.res h (f.onValues A p) := by
  funext ⟨v⟩
  by_cases u : Good U A
  · change f.linear v.choose v.choose_spec (D.res h p ⟨v⟩) = _
    rw [D.res_apply h p u v,E.res_apply h _ u v,restrictPiece,restrictPiece,
      LinearMap.comp_apply,LinearMap.comp_apply,f.change,f.res]
    rfl
  · have e : D.res h p = 0 := funext fun _ => dif_neg u
    rw [e,map_zero]
    symm
    exact dif_neg u

def before : D.system ⟶ E.system where
  app V := ModuleCat.ofHom (f.onValues V.unop)
  naturality := by
    intro A B h
    ext p
    exact f.onValues_res h.unop.le p

def hom : D.sheaf ⟶ E.sheaf :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f.before

theorem hom_unit (p : D.system.obj (op A)) :
    f.hom.app A (sheafUnit D.system A p) =
      sheafUnit E.system A (f.before.app (op A) p) := by
  have h := (PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).unit.naturality f.before
  exact CategoryTheory.congr_fun (congrArg (fun u => PresheafOfModules.Hom.app u (op A)) h.symm) p

end Arrow
end WeightCocycle
end
end RationalCurves
