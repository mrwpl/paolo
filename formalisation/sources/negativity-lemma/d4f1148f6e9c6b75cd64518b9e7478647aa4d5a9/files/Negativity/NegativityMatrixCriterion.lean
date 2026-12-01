import Negativity.NegativityPrepMatrix

/-! The finite-dimensional sign step in Kollár–Mori 3.41.  The geometric
premises (negative definiteness and nonnegative intersection of distinct
curves) are explicit hypotheses, not claims about any constructed surface. -/

namespace Negativity

private def positivePart {ι : Type*} (a : ι → ℚ) (i : ι) : ℚ :=
  if 0 ≤ a i then a i else 0

private def negativePart {ι : Type*} (a : ι → ℚ) (i : ι) : ℚ :=
  if 0 ≤ a i then 0 else -a i

private theorem positivePart_nonneg {ι : Type*} (a : ι → ℚ) (i : ι) :
    0 ≤ positivePart a i := by
  unfold positivePart
  split_ifs with h <;> simp [h]

private theorem negativePart_nonneg {ι : Type*} (a : ι → ℚ) (i : ι) :
    0 ≤ negativePart a i := by
  unfold negativePart
  split_ifs with h
  · simp
  · exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))

private theorem positivePart_sub_negativePart {ι : Type*} (a : ι → ℚ) (i : ι) :
    positivePart a i - negativePart a i = a i := by
  unfold positivePart negativePart
  split_ifs <;> ring

private theorem negativePart_eq_zero_of_positivePart_pos {ι : Type*}
    (a : ι → ℚ) (i : ι) (h : 0 < positivePart a i) :
    negativePart a i = 0 := by
  unfold positivePart at h
  unfold negativePart
  split_ifs <;> simp_all

theorem negative_definite_matrix_nonneg_rows_coefficients_nonpos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ι → ℚ) (a : ι → ℚ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ b i j)
    (hnegative : ∀ v : ι → ℚ, (∀ i, 0 ≤ v i) →
      (∃ i, 0 < v i) → (∑ i, v i * (∑ j, b i j * v j)) < 0)
    (hrow : ∀ i, 0 ≤ ∑ j, b i j * a j) :
    ∀ i, a i ≤ 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨i₀, hi₀⟩ := h
  let p : ι → ℚ := positivePart a
  let n : ι → ℚ := negativePart a
  have hp : ∀ i, 0 ≤ p i := positivePart_nonneg a
  have hn : ∀ i, 0 ≤ n i := negativePart_nonneg a
  have hpi₀ : 0 < p i₀ := by
    simp [p, positivePart, le_of_lt hi₀, hi₀]
  obtain ⟨i, hpi, hrowp⟩ :=
    negative_quadratic_form_has_negative_component b p hp
      (hnegative p hp ⟨i₀, hpi₀⟩)
  have hni : n i = 0 := negativePart_eq_zero_of_positivePart_pos a i hpi
  have hrown : 0 ≤ ∑ j, b i j * n j := by
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst j
      simp [hni]
    · exact mul_nonneg (hoff i j hij) (hn j)
  have hdecomp : (∑ j, b i j * a j) =
      (∑ j, b i j * p j) - (∑ j, b i j * n j) := by
    simp_rw [← positivePart_sub_negativePart a]
    simp only [p, n, mul_sub, Finset.sum_sub_distrib]
  have := hrow i
  rw [hdecomp] at this
  linarith

end Negativity
