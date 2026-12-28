import RationalCurves.JetWeightPresheaf

/-! Canonical coordinates in any specified chart. The same coefficient
description holds after sheafification. -/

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
variable {W : Weights k} {m : ℕ} {U : Charts X J} (D : WeightCocycle U W r m)

variable (i j : J) (a : A ≤ U.domain i) (b : A ≤ U.domain j)

def display (i : J) (a : A ≤ U.domain i) :
    D.system.obj (op A) ≃ₗ[Γ(X,A)] W.space Γ(X,A) r m :=
  (D.read ⟨i,a⟩).trans (D.reexpress a (show Good U A from ⟨i,a⟩).choose_spec)

theorem display_change (s : D.system.obj (op A)) :
    D.display i a s = D.act i j a b (D.display j b s) :=
  (D.mul i j _ a b (show Good U A from ⟨i,a⟩).choose_spec (D.read ⟨i,a⟩ s)).symm

theorem display_res (h : B ≤ A) (s : D.system.obj (op A)) :
    D.display i (h.trans a) (D.system.map (homOfLE h).op s) =
      W.restrictPolynomial (restriction h) m r (D.display i a s) := by
  let u : Good U A := ⟨i,a⟩
  let v := u.down h
  let t : Value U W r m A := s
  change D.act i v.choose _ v.choose_spec (D.res h t ⟨v⟩) =
    W.restrictPolynomial (restriction h) m r (D.act i u.choose a u.choose_spec (t ⟨u⟩))
  rw [D.res_apply h t u v,restrictPiece,LinearMap.comp_apply,D.mul,D.restrict]

def chart : LocalCoordinates D.system (U.domain i) (W.Mon r m) where
  coord A a := (D.display i a).trans (W.monomialBasis Γ(X,A) r m).equivFun
  compat a h s n := by
    rename_i A B
    exact (congrArg (fun y => (W.monomialBasis Γ(X,B) r m).repr y n)
      (D.display_res i a h s)).trans
        (W.restrictPolynomial_repr (restriction h) m (D.display i a s) n)

def realize (i : J) (a : A ≤ U.domain i) :
    W.space Γ(X,A) r m ≃ₗ[Γ(X,A)] Γ(D.sheaf,A) :=
  (D.display i a).symm.trans ((D.chart i).unitEquiv a)

theorem realize_res (h : B ≤ A) (p : W.space Γ(X,A) r m) :
    D.sheaf.res h (D.realize i a p) =
      D.realize i (h.trans a) (W.restrictPolynomial (restriction h) m r p) := by
  refine (sheafUnit_res D.system h ((D.display i a).symm p)).trans ?_
  refine congrArg (sheafUnit D.system B) ?_
  apply (D.display i (h.trans a)).injective
  rw [D.display_res i a h,LinearEquiv.apply_symm_apply]
  exact ((D.display i (h.trans a)).apply_symm_apply _).symm

theorem realize_change (p : W.space Γ(X,A) r m) :
    D.realize i a (D.act i j a b p) = D.realize j b p := by
  refine congrArg (sheafUnit D.system A) ?_
  apply (D.display i a).injective
  refine ((D.display i a).apply_symm_apply _).trans ?_
  exact (congrArg (D.act i j a b) ((D.display j b).apply_symm_apply p).symm).trans
    (D.display_change i j a b _).symm

end WeightCocycle
end
end RationalCurves
