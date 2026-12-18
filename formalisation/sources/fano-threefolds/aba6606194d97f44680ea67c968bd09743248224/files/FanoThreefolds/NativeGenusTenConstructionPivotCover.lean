import FanoThreefolds.NativeGenusTenConstructionModel
import Mathlib.Tactic.FinCases

namespace FanoThreefolds.PanelE.GenusTen.Adjoint

variable {K : Type*} [CommRing K] [NoZeroDivisors K] {x : Fin 14 → K}

/-- If all six off-diagonal mixed entries vanish, six Pfaffians through 0
give the squares of the six within-triple entries, up to sign. -/
private theorem within_triples_zero
    (van : ∀ q, pluckerPfaffians (fun a b : K => a * b) (adjointPlucker x) q = 0)
    (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) (h4 : x 4 = 0) (h5 : x 5 = 0) :
    x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 ∧ x 9 = 0 ∧ x 10 = 0 ∧ x 11 = 0 := by
  have q10 : x 10 * x 4 - (-x 11) * x 2 + x 6 * x 6 = 0 := van 10
  have q5 : (-x 9) * x 5 - (-x 11) * x 0 + (-x 7) * x 7 = 0 := van 5
  have q3 : (-x 9) * x 3 - x 10 * x 1 + x 8 * x 8 = 0 := van 3
  have q9 : (-x 9) * x 9 - (-x 7) * x 1 + x 8 * x 0 = 0 := van 9
  have q14 : x 10 * x 10 - x 6 * x 3 + x 8 * x 2 = 0 := van 14
  have q16 : (-x 11) * x 11 - x 6 * x 5 + (-x 7) * x 4 = 0 := van 16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [h4, h2] using q10
  · simpa [h5, h0] using q5
  · simpa [h3, h1] using q3
  · simpa [h1, h0] using q9
  · simpa [h3, h2] using q14
  · simpa [h5, h4] using q16

/-- The remaining mixed entries are u, v and −(u+v). Pfaffians 1245, 1346
and 2356 give their pairwise products, so u and v also vanish. -/
theorem eq_zero_of_pivots_eq_zero
    (van : ∀ q, pluckerPfaffians (fun a b : K => a * b) (adjointPlucker x) q = 0)
    (pivots : ∀ i : Fin 6, x (Fin.castAdd 8 i) = 0) : x = 0 := by
  have h0 : x 0 = 0 := pivots 0
  have h1 : x 1 = 0 := pivots 1
  have h2 : x 2 = 0 := pivots 2
  have h3 : x 3 = 0 := pivots 3
  have h4 : x 4 = 0 := pivots 4
  have h5 : x 5 = 0 := pivots 5
  obtain ⟨h6, h7, h8, h9, h10, h11⟩ := within_triples_zero van h0 h1 h2 h3 h4 h5
  have q23 : x 8 * x 11 - x 12 * x 13 + x 0 * x 2 = 0 := van 23
  have q27 : x 7 * x 10 - x 12 * (-(x 12 + x 13)) + x 1 * x 4 = 0 := van 27
  have q32 : x 6 * x 9 - x 13 * (-(x 12 + x 13)) + x 3 * x 5 = 0 := van 32
  have uv : x 12 * x 13 = 0 := by simpa [h8, h0] using q23
  have us : x 12 * (x 12 + x 13) = 0 := by
    simpa only [h7, h1, zero_mul, add_zero, zero_sub, mul_neg, neg_neg] using q27
  rw [mul_add, uv, add_zero] at us
  have h12 : x 12 = 0 := mul_self_eq_zero.mp us
  have h13 : x 13 = 0 := by simpa [h6, h3, h12] using q32
  funext i
  change x i = 0
  fin_cases i <;> assumption

/-- Over every residue field, a nonzero solution of the frozen Pfaffians
belongs to one of the six mixed-coordinate charts. -/
theorem exists_pivot
    (van : ∀ q, pluckerPfaffians (fun a b : K => a * b) (adjointPlucker x) q = 0)
    (nonzero : x ≠ 0) : ∃ i : Fin 6, x (Fin.castAdd 8 i) ≠ 0 := by
  by_contra missing
  apply nonzero
  apply eq_zero_of_pivots_eq_zero van
  intro i
  by_contra hi
  exact missing ⟨i, hi⟩

end FanoThreefolds.PanelE.GenusTen.Adjoint
