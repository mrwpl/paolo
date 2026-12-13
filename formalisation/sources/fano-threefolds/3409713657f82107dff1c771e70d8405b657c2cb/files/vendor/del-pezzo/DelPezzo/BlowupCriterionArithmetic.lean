import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

universe u
namespace DelPezzo

private theorem integer_mul_pred_nonneg (b : ℤ) : 0 ≤ b * (b - 1) := by
  rcases le_or_gt b 0 with hb | hb
  · exact mul_nonneg_of_nonpos_of_nonpos hb (by omega)
  · exact mul_nonneg hb.le (by omega)

private theorem multiplicities_zero_or_one {ι : Type u} (S : Finset ι) (m : ι → ℤ)
    (hg : ∑ p ∈ S, m p * (m p - 1) ≤ 0) :
    ∀ p ∈ S, m p = 0 ∨ m p = 1 := by
  intro p hp
  have h := (Finset.single_le_sum (f := fun i => m i * (m i - 1))
    (fun i _ => integer_mul_pred_nonneg (m i)) hp).trans hg
  rcases mul_eq_zero.mp (le_antisymm h (integer_mul_pred_nonneg (m p))) with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

private theorem sum_multiplicities_eq_card_ones {ι : Type u} (S : Finset ι) (m : ι → ℤ)
    (hm : ∀ p ∈ S, m p = 0 ∨ m p = 1) :
    ∑ p ∈ S, m p = ((S.filter fun p => m p = 1).card : ℤ) := by
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases hm p hp with h | h <;> simp [h]

private theorem exists_subset_of_genus_sum_nonpos {ι : Type u} (S : Finset ι)
    (m : ι → ℤ) (r : ℕ) (hg : ∑ p ∈ S, m p * (m p - 1) ≤ 0)
    (hr : (r : ℤ) ≤ ∑ p ∈ S, m p) :
    ∃ T ⊆ S, T.card = r ∧ ∀ p ∈ T, m p = 1 := by
  classical
  rw [sum_multiplicities_eq_card_ones S m (multiplicities_zero_or_one S m hg)] at hr
  have he : r ≤ (S.filter fun p => m p = 1).card := by exact_mod_cast hr
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq he
  exact ⟨T, hT.trans (Finset.filter_subset _ _), hcard,
    fun p hp => (Finset.mem_filter.mp (hT hp)).2⟩

/-- The genus bound and nonpositive anticanonical degree force one of the
three marked plane-curve configurations of Theorem 2.17. -/
theorem classify_plane_curve_multiplicities {ι : Type u} (S : Finset ι) (a : ℤ)
    (m : ι → ℤ) (hc : S.card ≤ 8) (ha : 1 ≤ a) (hm : ∀ p ∈ S, 0 ≤ m p)
    (hs : 3 * a ≤ ∑ p ∈ S, m p)
    (hg : ∑ p ∈ S, m p * (m p - 1) ≤ (a - 1) * (a - 2)) :
    (a = 1 ∧ ∃ T ⊆ S, T.card = 3 ∧ ∀ p ∈ T, m p = 1) ∨
    (a = 2 ∧ ∃ T ⊆ S, T.card = 6 ∧ ∀ p ∈ T, m p = 1) ∨
    (a = 3 ∧ S.card = 8 ∧ ∃ p ∈ S, m p = 2 ∧ ∀ q ∈ S, q ≠ p → m q = 1) := by
  classical
  let s := ∑ p ∈ S, m p
  let g := ∑ p ∈ S, m p * (m p - 1)
  let q := ∑ p ∈ S, m p ^ 2
  change 3 * a ≤ s at hs
  change g ≤ (a - 1) * (a - 2) at hg
  have count : (S.card : ℤ) ≤ 8 := by exact_mod_cast hc
  have sqsum : q = g + s := by
    dsimp only [q, g, s]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have cauchy : s ^ 2 ≤ 8 * q :=
    (sq_sum_le_card_mul_sum_sq (s := S) (f := m)).trans
      (mul_le_mul_of_nonneg_right count (Finset.sum_nonneg fun i _ => sq_nonneg (m i)))
  have bound : a ≤ 4 := by
    by_contra! h
    have prod : 0 ≤ (s - 3*a) * (s + 3*a - 8) := mul_nonneg (by omega) (by omega)
    have large : 16 < a^2 := by nlinarith [sq_nonneg (a - 5)]
    nlinarith only [prod, large, cauchy, sqsum, hg]
  have linear : 2*s - (S.card : ℤ)*2 ≤ g := by
    have h := Finset.sum_le_sum (s := S) fun i _ =>
      (show 2*m i - 2 ≤ m i * (m i - 1) by nlinarith [integer_mul_pred_nonneg (m i - 1)])
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  have small : a ≤ 3 := by
    by_contra! h
    have eq : a = 4 := by omega
    rw [eq] at hg hs
    linarith
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 by omega) with h | h | h
  · subst a
    exact Or.inl ⟨rfl, exists_subset_of_genus_sum_nonpos S m 3
      (by change g ≤ 0; linarith) (by change (3 : ℤ) ≤ s; omega)⟩
  · subst a
    exact Or.inr (Or.inl ⟨rfl, exists_subset_of_genus_sum_nonpos S m 6
      (by change g ≤ 0; linarith) (by change (6 : ℤ) ≤ s; omega)⟩)
  · subst a
    have budget : g ≤ 2 := by linarith
    obtain ⟨p, hp, htwo⟩ : ∃ p ∈ S, 2 ≤ m p := by
      by_contra! h
      have le := Finset.sum_le_sum (s := S) fun i hi => (show m i ≤ (1 : ℤ) by
        have := h i hi; omega)
      have low : s ≤ (S.card : ℤ) := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using le
      omega
    have localBudget : m p * (m p - 1) ≤ 2 :=
      (Finset.single_le_sum (f := fun i => m i * (m i - 1))
        (fun i _ => integer_mul_pred_nonneg (m i)) hp).trans budget
    have mp : m p = 2 := by nlinarith [sq_nonneg (m p - 2)]
    let B := S.erase p
    have split := S.sum_erase_add (fun i => m i * (m i - 1)) hp
    rw [mp] at split
    have zeroBudget : ∑ i ∈ B, m i * (m i - 1) ≤ 0 := by
      change (∑ i ∈ B, m i * (m i - 1)) + 2 * (2 - 1) = g at split
      linarith
    let U := B.filter fun i => m i = 1
    have ones : ∑ i ∈ B, m i = (U.card : ℤ) :=
      sum_multiplicities_eq_card_ones B m (multiplicities_zero_or_one B m zeroBudget)
    have mass : (U.card : ℤ) + 2 = s := by
      rw [← ones, ← mp]
      exact S.sum_erase_add m hp
    have cut : B.card + 1 = S.card := Finset.card_erase_add_one hp
    have sub : U.card ≤ B.card := Finset.card_filter_le _ _
    have same : U.card = B.card := by omega
    have allOne : ∀ i ∈ B, m i = 1 := Finset.card_filter_eq_iff.mp same
    exact Or.inr (Or.inr ⟨rfl, by omega, p, hp, mp,
      fun i hi hne => allOne i (Finset.mem_erase.mpr ⟨hne, hi⟩)⟩)

end DelPezzo
