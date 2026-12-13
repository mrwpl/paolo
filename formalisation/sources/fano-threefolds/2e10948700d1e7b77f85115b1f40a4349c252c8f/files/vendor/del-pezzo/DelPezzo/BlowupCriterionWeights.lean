import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
universe u v

namespace DelPezzo.BlowupCriterion

/-- Positive multiplicities of a nonempty family preserve the strict
anticanonical degree bound under addition of all its prime components. -/
theorem weighted_order_sum_lt {ι : Type u} {α : Type v} (S : Finset α)
    (a : ι →₀ ℕ) (ha : a ≠ 0) (degree : ι → ℤ) (m : ι → α → ℕ)
    (h : ∀ C, ∑ p ∈ S, (m C p : ℤ) < 3 * degree C) :
    (∑ p ∈ S, ((a.sum fun C n => n * m C p : ℕ) : ℤ)) <
      3 * a.sum (fun C n => (n : ℤ) * degree C) := by
  classical
  simp only [Finsupp.sum, Nat.cast_sum, Nat.cast_mul]
  calc
    ∑ p ∈ S, ∑ C ∈ a.support, (a C : ℤ) * (m C p : ℤ) =
        ∑ C ∈ a.support, (a C : ℤ) * ∑ p ∈ S, (m C p : ℤ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun C _ => (Finset.mul_sum ..).symm
    _ < ∑ C ∈ a.support, (a C : ℤ) * (3 * degree C) := by
      apply Finset.sum_lt_sum_of_nonempty (Finsupp.support_nonempty_iff.mpr ha)
      intro C hC
      have hC' : 0 < a C := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hC)
      exact mul_lt_mul_of_pos_left (h C) (by exact_mod_cast hC')
    _ = 3 * ∑ C ∈ a.support, (a C : ℤ) * degree C := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun C _ => by ring

theorem card_le_sum_orders {α : Type u} {S T : Finset α} (h : T ⊆ S) (m : α → ℕ)
    (hm : ∀ p ∈ T, 1 ≤ m p) : T.card ≤ ∑ p ∈ S, m p := by
  calc
    T.card = ∑ _ ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, m p := Finset.sum_le_sum hm
    _ ≤ ∑ p ∈ S, m p := Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => Nat.zero_le _

theorem card_lt_sum_orders {α : Type u} {S : Finset α} (m : α → ℕ)
    (hm : ∀ p ∈ S, 1 ≤ m p) {q : α} (hq : q ∈ S) (hd : 2 ≤ m q) :
    S.card < ∑ p ∈ S, m p := by
  have h := Finset.sum_lt_sum hm (show ∃ p ∈ S, 1 < m p from ⟨q, hq, hd⟩)
  simpa using h

end DelPezzo.BlowupCriterion
