import RationalCurves.TwistFromASection
import MiyaokaMori.AlgebraicGeometry.Cohomology.Vanishing.Stacks0b5tNoetherian

/-! Ordinary Serre on each of finitely many rows suffices when a
fixed positive shift works beyond a uniform threshold. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

theorem bound_rows (P : ℕ → ℕ → Prop) (h : ∀ a, ∃ N : ℕ, ∀ b ≥ N, P a b)
    (n : ℕ) : ∃ N : ℕ, ∀ a < n, ∀ b ≥ N, P a b := by
  induction n with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨p,hp⟩ := h n
    refine ⟨max m p,fun a ha b hb => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h'|rfl
    · exact hm _ h' _ (max_le_iff.mp hb).1
    · exact hp _ (max_le_iff.mp hb).2

theorem sum_threshold (P : ℕ → ℕ → Prop)
    (row : ∀ a, ∃ N : ℕ, ∀ b ≥ N, P a b)
    (col : ∀ b, ∃ N : ℕ, ∀ a ≥ N, P a b)
    (step : ∃ p N : ℕ, 0 < p ∧ ∀ a b : ℕ, N ≤ a+b → P a b → P (p+a) b) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b → P a b := by
  obtain ⟨p,N,hp,hs⟩ := step
  obtain ⟨M,hM⟩ := bound_rows P row p
  obtain ⟨L,hL⟩ := bound_rows (fun b a => P a b) col (M+N)
  refine ⟨L+M+N,fun a b h => ?_⟩
  by_cases hb : b < M+N
  · exact hL b hb a (by omega)
  clear h
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < p
    · exact hM a ha b (by omega)
    simpa only [Nat.add_sub_of_le (le_of_not_gt ha)] using
      hs (a-p) b (by omega) (ih (a-p) (by omega))

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
  [IsProper f] (A B F : X.Modules) [A.IsLineBundle] [B.IsLineBundle] [F.IsCoherent]

include f in
theorem row_serre (hB : IsAmple B) (a : ℕ) :
    ∃ N : ℕ, ∀ b ≥ N, Acyclic (twist A B F a b) := by
  have := coherent_twist (tensorPow A a) F
  obtain ⟨N,hN⟩ := sheafCohomology_tensor_pow_subsingleton_of_isAmple_of_isProper_over_noetherianRing
    f B hB (Scheme.Modules.tensor F (tensorPow A a))
  exact ⟨N,fun b hb => Acyclic.iso (F := Scheme.Modules.tensor
    (Scheme.Modules.tensor F (tensorPow A a)) (tensorPow B b)) (hN b hb)
      (tensorAssocIso _ _ _)⟩

include f in
theorem col_serre (hA : IsAmple A) (b : ℕ) :
    ∃ N : ℕ, ∀ a ≥ N, Acyclic (twist A B F a b) := by
  obtain ⟨N,hN⟩ := row_serre f B A F hA b
  exact ⟨N,fun a ha => (hN a ha).iso (tensorCongrRightIso F (commute _ _))⟩

end
end RationalCurves.Positivity
