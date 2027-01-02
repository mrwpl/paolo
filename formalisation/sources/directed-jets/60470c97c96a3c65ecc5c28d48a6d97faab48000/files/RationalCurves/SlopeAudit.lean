import RationalCurves.HarmonicSlope

/-! Independent numerical checks for the harmonic choice and the degree contradiction. -/

namespace RationalCurves.Weights

theorem interval_checked {r δ : ℕ} (hr : 0 < r) (hδ : 0 < δ) (a d : ℚ) (hd : 0 < d) :
    ∃ b : ℕ, 0 < b ∧
      r * (δ : ℚ) * a < d * ∑ i ∈ Finset.range (δ*b), (((i+1 : ℕ) : ℚ))⁻¹ ∧
      ∃ t : ℚ, a / b < t ∧
        t < d * (∑ i ∈ Finset.range (δ*b), (((i+1 : ℕ) : ℚ))⁻¹) / (r * ((δ*b : ℕ) : ℚ)) :=
  choose_twist r δ hr hδ a d hd

theorem degree_checked (k r : ℕ) [NeZero k] [NeZero r] (d t : ℚ)
    (h : t < d * (∑ i ∈ Finset.range k, (((i+1 : ℕ) : ℚ))⁻¹) / (r * (k : ℚ)))
    (N s : ℕ) (hs : 0 < s) :
    ∃ m : ℕ, N < m ∧ s ∣ m ∧ k.factorial ∣ m ∧ ∃ z : ℤ, m * t = (z : ℚ) ∧
      ∀ D : ℚ, D ≤ -(d * ((∑ M : (jet k).Mon r m, ∑ q, M.exp (q, 0) : ℕ) : ℚ)) →
        D + (z : ℚ) * Fintype.card ((jet k).Mon r m) < 0 :=
  divisible_obstruction k r d t h N s hs

#check interval_checked
#check degree_checked
#print axioms jet_sum
#print axioms harmonic_unbounded
#print axioms choose_twist
#print axioms scaled_limit
#print axioms eventual_slope
#print axioms determinant_obstruction
#print axioms divisible_obstruction
#print axioms interval_checked
#print axioms degree_checked

end RationalCurves.Weights
