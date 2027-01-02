import RationalCurves.MultiplyByFrame

/-! Raising one exponent by a fixed positive step. Neither the
coherent sheaf nor its restriction is assumed locally free. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X : Scheme.{u}} (A B F : X.Modules)

abbrev twist (a b : ℕ) := Scheme.Modules.tensor F (blend A B a b)

def leftStep (p a b : ℕ) :
    Scheme.Modules.tensor (Scheme.Modules.tensor F (tensorPow A p)) (blend A B a b) ≅
    twist A B F (p+a) b :=
  tensorAssocIso _ _ _ ≪≫ tensorCongrRightIso F
    ((tensorAssocIso _ _ _).symm ≪≫ tensorCongrLeftIso (tensorIsoTensorObj _ _ ≪≫ (tensorPowAddIso A p a).symm) _)

variable [IsNoetherian X] [A.IsLineBundle] [B.IsLineBundle] [F.IsCoherent]

theorem raise_left (x : X) (h : IsAmple A)
    (hv : ∀ y : X, x ∉ closure {y} →
      ∀ M : (X.pointClosure y).Modules, M.IsCoherent →
      Mixed ((Scheme.Modules.pullback (X.pointClosureι y)).obj A)
        ((Scheme.Modules.pullback (X.pointClosureι y)).obj B) M) :
    ∃ p N : ℕ, 0 < p ∧ ∀ a b : ℕ, N ≤ a+b →
      Acyclic (twist A B F a b) → Acyclic (twist A B F (p+a) b) := by
  obtain ⟨p,hp,s,hx,_⟩ := h.2 x
  have := coherent_twist (tensorPow A p) F
  obtain ⟨N,hN⟩ := off_point A B x (multiply F s) (multiply_bijective F s x hx) hv
  exact ⟨p,N,hp,fun a b hab ha => (hN a b hab ha).iso (leftStep A B F p a b)⟩

end
end RationalCurves.Positivity
