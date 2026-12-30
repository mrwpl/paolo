import RationalCurves.HarmonicSlope

/-! Choose the order strictly above one, so the section
calculation on weighted projective space applies in all ranks. -/

namespace RationalCurves.Weights

theorem order (r δ : ℕ) (hr : 0 < r) (hδ : 0 < δ)
    (a d : ℤ) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ b : ℕ, 0 < b ∧ 2 ≤ δ*b ∧
      (r : ℚ) * δ * a < (d : ℚ) * harmonic (δ*b) ∧
      ∃ t : ℚ, 0 < t ∧ (a : ℚ) / b < t ∧
        t < (d : ℚ) * harmonic (δ*b) / (r * ((δ*b : ℕ) : ℚ)) := by
  obtain ⟨z,hz,h,t,ht,ht'⟩ :=
    choose_twist r (δ*2) hr (by positivity) ((a : ℚ)/2) d (by exact_mod_cast hd)
  rw [Nat.mul_assoc] at h ht'
  have hh : (r : ℚ) * ((δ*2 : ℕ) : ℚ) * (a / 2 : ℚ) = (r : ℚ) * δ * a := by
    push_cast
    ring
  rw [hh] at h
  have he : (a : ℚ) / ((2*z : ℕ) : ℚ) = (a / 2 : ℚ) / z := by
    rw [Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div]
  refine ⟨2*z,by positivity,?_,h,t,lt_of_le_of_lt (by positivity) ht,he.trans_lt ht,ht'⟩
  exact le_trans (Nat.le_mul_of_pos_right 2 hz) (Nat.le_mul_of_pos_left _ hδ)

end RationalCurves.Weights
