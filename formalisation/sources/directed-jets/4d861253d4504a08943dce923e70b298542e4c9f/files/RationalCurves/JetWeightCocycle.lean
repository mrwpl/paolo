import RationalCurves.WeightedSheafExterior

/-! Descent of the modules in one weight. The gluing maps can be
nonlinear substitutions on the algebra. They act linearly in each
weight and commute with coefficient restriction. -/

open AlgebraicGeometry CategoryTheory Opposite Module
open scoped Classical
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {X : Scheme.{u}} {A B C : X.Opens} {J : Type v} {k r : ℕ} [NeZero k]

structure WeightCocycle (U : Charts X J) (W : Weights k) (r m : ℕ) where
  act : ∀ (i j : J) {A : X.Opens}, A ≤ U.domain i → A ≤ U.domain j →
    Module.End Γ(X,A) (W.space Γ(X,A) r m)
  ident : ∀ i {A} (a : A ≤ U.domain i) p, act i i a a p = p
  mul : ∀ i j l {A} (a : A ≤ U.domain i) (b : A ≤ U.domain j) (c : A ≤ U.domain l) p,
    act i j a b (act j l b c p) = act i l a c p
  restrict : ∀ i j {A B} (a : A ≤ U.domain i) (b : A ≤ U.domain j) (h : B ≤ A) p,
    W.restrictPolynomial (restriction h) m r (act i j a b p) =
    act i j (h.trans a) (h.trans b) (W.restrictPolynomial (restriction h) m r p)

namespace WeightCocycle
variable {W : Weights k} {m : ℕ} {U : Charts X J} (D : WeightCocycle U W r m)

def Good (U : Charts X J) (A : X.Opens) := ∃ i, A ≤ U.domain i

theorem Good.down {U : Charts X J} (h : Good U A) (l : B ≤ A) : Good U B :=
  ⟨h.choose,l.trans h.choose_spec⟩

def reexpress {i j : J} (a : A ≤ U.domain i) (b : A ≤ U.domain j) :
    W.space Γ(X,A) r m ≃ₗ[Γ(X,A)] W.space Γ(X,A) r m :=
  LinearEquiv.ofLinear (D.act i j a b) (D.act j i b a)
    (LinearMap.ext fun p => (D.mul i j i a b a p).trans (D.ident i a p))
    (LinearMap.ext fun p => (D.mul j i j b a b p).trans (D.ident j b p))

def restrictPiece (u : Good U A) (v : Good U B) (h : B ≤ A) :
    W.space Γ(X,A) r m →ₛₗ[restriction h] W.space Γ(X,B) r m :=
  (D.act v.choose u.choose v.choose_spec (h.trans u.choose_spec)).comp
    (W.restrictPolynomial (restriction h) m r)

theorem stay (u : Good U A) (p : W.space Γ(X,A) r m) : D.restrictPiece u u le_rfl p = p := by
  rw [restrictPiece,LinearMap.comp_apply, D.ident]
  apply Subtype.ext
  change MvPolynomial.map (restriction (le_refl A)) p.val = p.val
  rw [ring_res_id,MvPolynomial.map_id]

theorem twice (u : Good U A) (v : Good U B) (w : Good U C) (g : C ≤ B) (h : B ≤ A)
    (p : W.space Γ(X,A) r m) :
    D.restrictPiece v w g (D.restrictPiece u v h p) = D.restrictPiece u w (g.trans h) p := by
  simp only [restrictPiece,LinearMap.comp_apply,D.restrict,D.mul]
  apply congrArg
  apply Subtype.ext
  change MvPolynomial.map (restriction g) (MvPolynomial.map (restriction h) p.val) = _
  rw [MvPolynomial.map_map,ring_res_res]
  rfl

end WeightCocycle
end
end RationalCurves
