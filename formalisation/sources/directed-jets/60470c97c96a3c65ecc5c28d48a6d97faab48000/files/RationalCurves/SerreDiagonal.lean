import RationalCurves.ExchangeTwist

/-! Start with Serre vanishing along the H-axis. Exchange H for
A^q at fixed total count, never falling below the support threshold. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

theorem diagonal (P : ℕ → ℕ → Prop) (q : ℕ) (hq : 0 < q)
    (h0 : ∃ N : ℕ, ∀ b ≥ N, P 0 b)
    (step : ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b → P a (b+1) → P (q+a) b) :
    ∃ N : ℕ, ∀ m ≥ N, P (q*m) 0 := by
  obtain ⟨r,hr⟩ := h0
  obtain ⟨t,ht⟩ := step
  have h : ∀ i b : ℕ, r+t+1 ≤ i+b → P (q*i) b := by
    intro i
    induction i with
    | zero => intro b hb; rw [mul_zero]; exact hr b (by omega)
    | succ i ih =>
      intro b hb
      rw [Nat.mul_succ,add_comm]
      exact ht (q*i) b (by have := Nat.le_mul_of_pos_left i hq; omega) (ih _ (by omega))
  exact ⟨r+t+1,fun m hm => h m 0 (by omega)⟩

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
  [IsProper f] [IsIntegral X] (A H : X.Modules) [A.IsLineBundle] [H.IsLineBundle]

include f in
theorem diagonal_serre (hH : IsAmple H)
    (hA : ∀ y : X, genericPoint X ∉ closure {y} →
      IsAmple ((Scheme.Modules.pullback (X.pointClosureι y)).obj A))
    (q : ℕ) (hq : 0 < q) (s : Γ(difference A H q,⊤))
    (hs : genericPoint X ∈ (difference A H q).nonvanishingLocus s)
    (F : X.Modules) [F.IsCoherent] :
    ∃ N : ℕ, ∀ m ≥ N, Acyclic (Scheme.Modules.tensor F (tensorPow A (q*m))) := by
  obtain ⟨N,hN⟩ := diagonal (fun a b => Acyclic (twist A H F a b))
    q hq (row_serre f A H F hH 0) (exchange A H F f hH hA q s hs)
  exact ⟨N,fun m hm => (hN m hm).iso (tensorCongrRightIso F (tensorUnitIso _))⟩

end
end RationalCurves.Positivity
