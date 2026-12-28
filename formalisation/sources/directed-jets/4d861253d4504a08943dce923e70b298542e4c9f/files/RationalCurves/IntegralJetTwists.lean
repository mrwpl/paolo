import RationalCurves.JetOrder

/-! Clear a fixed rational twist and take multiples. This gives
a sign for every sufficiently high tensor power of the same line
bundle, as required when invoking Serre vanishing. -/

open Filter
namespace RationalCurves.Weights

theorem clear_twist (k : ℕ) (t : ℚ) (ht : 0 < t) :
    ∃ q z : ℕ, 0 < q ∧ 0 < z ∧ ((q * k.factorial : ℕ) : ℚ) * t = z := by
  have hden : (t.den : ℚ) * t = t.num := by
    rw [mul_comm]
    exact ((div_eq_iff (by exact_mod_cast t.den_ne_zero : (t.den : ℚ) ≠ 0)).mp t.num_div_den).symm
  have hp : 0 < t.num := by
    have hn := t.den_pos
    exact_mod_cast (hden ▸ (show (0 : ℚ) < (t.den : ℚ) * t by positivity) :
      (0 : ℚ) < (t.num : ℚ))
  refine ⟨t.den,k.factorial*t.num.toNat,t.den_pos,
    Nat.mul_pos (Nat.factorial_pos _) (by omega),?_⟩
  rw [Nat.cast_mul,mul_comm (t.den : ℚ),mul_assoc,hden,Nat.cast_mul]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hp.le).symm

variable (k r : ℕ) [NeZero k] [NeZero r] (d : ℤ) (t : ℚ)
    (ht : t < d * harmonic k / (r * (k : ℚ))) (q z : ℕ)
    (hq : 0 < q) (hz : ((q * k.factorial : ℕ) : ℚ) * t = z)

include ht hq hz in
theorem strict_twist :
    ∀ᶠ w : ℕ in atTop, let m := w*q*k.factorial; ∀ D : ℤ, D ≤ -(d * ((jet k).exponent r m : ℤ)) →
        D + (w*z : ℕ) * ((jet k).count r m : ℤ) < 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (determinant_obstruction k r d t ht)
  filter_upwards [eventually_ge_atTop N] with w hw
  intro m D hD
  have hm : N ≤ m := hw.trans ((Nat.le_mul_of_pos_right _ hq).trans
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)))
  have h := hN m hm D (by exact_mod_cast hD)
  have e : (m : ℚ) * t = ((w*z : ℕ) : ℚ) := by
    rw [Nat.cast_mul w z,← hz,← mul_assoc,← Nat.cast_mul,← Nat.mul_assoc]
  rw [e] at h
  exact_mod_cast h

end RationalCurves.Weights
