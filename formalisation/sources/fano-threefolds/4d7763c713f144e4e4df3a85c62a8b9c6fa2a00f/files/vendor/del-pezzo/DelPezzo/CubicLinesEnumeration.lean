import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace DelPezzo.CubicLines

/-- Exceptional intersection equations in the coordinates dH − ∑ mᵢEᵢ. -/
def ExceptionalNumbers (v : ℤ × (Fin 6 → ℤ)) : Prop :=
  v.1 * v.1 - ∑ i, v.2 i * v.2 i = -1 ∧ -3 * v.1 + ∑ i, v.2 i = -1

private def mark (d t : ℤ) (S : Finset (Fin 6)) : ℤ × (Fin 6 → ℤ) :=
  (d, fun i => if i ∈ S then t else 0)

private def family (d t : ℤ) (n : ℕ) : Finset (ℤ × (Fin 6 → ℤ)) :=
  (univ.powersetCard n).image (mark d t)

private def candidates : Finset (ℤ × (Fin 6 → ℤ)) :=
  family 0 (-1) 1 ∪ family 1 1 2 ∪ family 2 1 5

private theorem sum_indicator (S : Finset (Fin 6)) (t : ℤ) :
    (∑ i : Fin 6, if i ∈ S then t else 0) = S.card * t := by
  rw [← sum_filter]
  simp

private theorem mark_numbers (S : Finset (Fin 6)) (d t : ℤ) :
    ExceptionalNumbers (mark d t S) ↔
      d * d - S.card * (t * t) = -1 ∧ -3 * d + S.card * t = -1 := by
  have squares : (∑ i : Fin 6, (if i ∈ S then t else 0) * (if i ∈ S then t else 0)) =
      ∑ i : Fin 6, if i ∈ S then t * t else 0 := by
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  simp only [ExceptionalNumbers, mark, squares, sum_indicator]

private theorem family_mem (v : ℤ × (Fin 6 → ℤ)) (d t : ℤ) (n : ℕ) :
    v ∈ family d t n ↔ ∃ S : Finset (Fin 6), S.card = n ∧ mark d t S = v := by
  simp [family]

private theorem degree_cases (d : ℤ) (m : Fin 6 → ℤ) (h : ExceptionalNumbers (d, m)) :
    d = 0 ∨ d = 1 ∨ d = 2 := by
  obtain ⟨hQ, hS⟩ := h
  change d * d - ∑ i, m i * m i = -1 at hQ
  change -3 * d + ∑ i, m i = -1 at hS
  have C := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 6))) (f := m)
  have hsum : ∑ i, m i = 3 * d - 1 := by omega
  have hsq : ∑ i, m i * m i = d * d + 1 := by omega
  rw [hsum] at C
  simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat, pow_two, hsq] at C
  by_cases low : d < 0
  · have h' : 0 ≤ (-1 - d) * (3 - d) := mul_nonneg (by omega) (by omega)
    nlinarith
  by_cases high : 2 < d
  · have h' : 0 ≤ (d - 3) * (d + 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  omega

/-- If the sum of the squares equals the sum, every integral entry is zero or one. -/
private theorem binary_entries (m : Fin 6 → ℤ) (h : ∑ i, m i * m i = ∑ i, m i) :
    ∀ i, m i = 0 ∨ m i = 1 := by
  have diff : ∑ i, m i * (m i - 1) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [sum_sub_distrib, h, sub_self]
  have positive (i : Fin 6) : 0 ≤ m i * (m i - 1) := by
    by_cases hi : 0 < m i
    · exact mul_nonneg hi.le (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  intro i
  have hi := single_le_sum (f := fun j => m j * (m j - 1)) (fun j _ => positive j) (mem_univ i)
  rw [diff] at hi
  rcases mul_eq_zero.mp (le_antisymm hi (positive i)) with hz | ho
  · exact Or.inl hz
  · exact Or.inr (by omega)

private theorem mem_family_of_entries (d t : ℤ) (ht : t = -1 ∨ t = 1) (n : ℕ)
    (m : Fin 6 → ℤ) (hm : ∀ i, m i = 0 ∨ m i = t) (hs : ∑ i, m i = n * t) :
    (d, m) ∈ family d t n := by
  let S := univ.filter (fun i => m i = t)
  have indicator (i : Fin 6) : (if i ∈ S then t else 0) = m i := by
    rcases hm i with h | h <;> simp [S, h] <;> omega
  have hc : (S.card : ℤ) * t = n * t := by
    rw [← sum_indicator, ← hs]
    exact sum_congr rfl fun i _ => indicator i
  refine (family_mem _ _ _ _).2 ⟨S, ?_, Prod.ext rfl (funext indicator)⟩
  rcases ht with rfl | rfl <;> simp at hc <;> exact_mod_cast hc

private theorem mem_candidates_iff (v : ℤ × (Fin 6 → ℤ)) :
    v ∈ candidates ↔ ExceptionalNumbers v := by
  rcases v with ⟨d, m⟩
  simp only [candidates, mem_union, family_mem]
  constructor
  · rintro ((⟨S, hc, e⟩ | ⟨S, hc, e⟩) | ⟨S, hc, e⟩) <;>
      rw [← e, mark_numbers, hc] <;> norm_num
  · intro h
    have hs : -3 * d + ∑ i, m i = -1 := h.2
    have hq : d * d - ∑ i, m i * m i = -1 := h.1
    rcases degree_cases d m h with rfl | rfl | rfl
    · left; left
      apply (family_mem _ _ _ _).1
      have hb := binary_entries (fun i => -m i) (by simp; omega)
      exact mem_family_of_entries _ _ (Or.inl rfl) _ m (fun i => by
        specialize hb i
        omega) (by omega)
    · left; right
      apply (family_mem _ _ _ _).1
      exact mem_family_of_entries _ _ (Or.inr rfl) _ m (binary_entries m (by omega)) (by omega)
    · right
      apply (family_mem _ _ _ _).1
      exact mem_family_of_entries _ _ (Or.inr rfl) _ m (binary_entries m (by omega)) (by omega)

private theorem family_card (d t : ℤ) (ht : t ≠ 0) (n : ℕ) :
    (family d t n).card = Nat.choose 6 n := by
  unfold family
  rw [card_image_of_injective, card_powersetCard, card_univ, Fintype.card_fin]
  intro S T h
  ext i
  have hi := congrArg (fun v : ℤ × (Fin 6 → ℤ) => v.2 i) h
  change (if i ∈ S then t else 0) = (if i ∈ T then t else 0) at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

private theorem families_disjoint {d e t t' : ℤ} {n n' : ℕ} (h : d ≠ e) :
    Disjoint (family d t n) (family e t' n') := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨S, _, rfl⟩ := (family_mem _ _ _ _).1 hv
  obtain ⟨T, _, he⟩ := (family_mem _ _ _ _).1 hw
  exact h (congrArg Prod.fst he).symm

private theorem candidates_card : candidates.card = 27 := by
  unfold candidates
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨families_disjoint (by decide), families_disjoint (by decide)⟩),
    card_union_of_disjoint (families_disjoint (by decide)),
    family_card 0 (-1) (by decide), family_card 1 1 (by decide), family_card 2 1 (by decide)]
  decide

/-- The six exceptional, fifteen pair-line and six five-point conic classes exhaust
the integer solutions of the exceptional equations for six blowup centres. -/
theorem fin27_equiv_exceptionalNumbers :
    Nonempty (Fin 27 ≃ {v : ℤ × (Fin 6 → ℤ) // ExceptionalNumbers v}) :=
  ⟨(Finset.equivFinOfCardEq candidates_card).symm.trans (Equiv.subtypeEquivRight mem_candidates_iff)⟩

end DelPezzo.CubicLines
