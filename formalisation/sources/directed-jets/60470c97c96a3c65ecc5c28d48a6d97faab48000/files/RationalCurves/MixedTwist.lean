import RationalCurves.VanishingExact

/-! Uniform vanishing as the sum of two exponents grows.
This predicate is stable under extensions and passage to the last
term of a short exact sequence with vanishing first two terms. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X : Scheme.{u}} (A B : X.Modules)

abbrev blend (a b : ℕ) := Scheme.Modules.tensor (tensorPow A a) (tensorPow B b)

def Mixed (F : X.Modules) : Prop :=
  ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b → Acyclic (Scheme.Modules.tensor F (blend A B a b))

variable [A.IsLineBundle] [B.IsLineBundle]

theorem mixed_exact {S : ShortComplex X.Modules} (h : S.ShortExact) :
    (Mixed A B S.X₁ → Mixed A B S.X₂ → Mixed A B S.X₃) ∧
    (Mixed A B S.X₁ → Mixed A B S.X₃ → Mixed A B S.X₂) := by
  constructor
  · rintro ⟨N,hN⟩ ⟨M,hM⟩
    exact ⟨max N M,fun a b t => (exact_twist (blend A B a b) h).1
      (hN a b ((max_le_iff.mp t).1)) (hM a b ((max_le_iff.mp t).2))⟩
  · rintro ⟨N,hN⟩ ⟨M,hM⟩
    exact ⟨max N M,fun a b t => (exact_twist (blend A B a b) h).2
      (hN a b ((max_le_iff.mp t).1)) (hM a b ((max_le_iff.mp t).2))⟩

theorem mixed_zero {F : X.Modules} (h : IsZero F) : Mixed A B F :=
  ⟨0,fun a b _ => acyclic_zero_twist (blend A B a b) h⟩

variable {A B} {F G : X.Modules}

theorem Mixed.iso (h : Mixed A B F) (e : F ≅ G) : Mixed A B G := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun a b ha => (hN a b ha).iso (tensorCongrLeftIso e _)⟩

def commute (P Q : X.Modules) : Scheme.Modules.tensor P Q ≅ Scheme.Modules.tensor Q P :=
  tensorIsoTensorObj P Q ≪≫ β_ P Q ≪≫ (tensorIsoTensorObj Q P).symm

theorem Mixed.symm (h : Mixed A B F) : Mixed B A F := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun a b ha => (hN b a ((add_comm a b) ▸ ha)).iso
    (tensorCongrRightIso F (commute _ _))⟩

end
end RationalCurves.Positivity
