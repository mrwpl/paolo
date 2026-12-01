import Negativity.ExceptionalCyclePrincipalCoefficients

/-! A denominator-cleared principal twist that cancels a strictly
negative coefficient must use a positive exponent. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem principal_exponent_pos_of_negative_boundary
    {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (D : QWeilDivisor Y) (n b a : ℕ)
    (hn : 0 < n) (hb : 0 < b)
    (h : Y.functionField) (hh : h ≠ 0)
    (y : Y) (hyneg : ((D : AlgebraicCycle Y ℚ) y) < 0)
    (hyzero : (((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
      QWeilDivisor Y) : AlgebraicCycle Y ℚ) y)) = 0) :
    0 < a := by
  by_contra hnot
  have ha0 : a = 0 := Nat.eq_zero_of_not_pos hnot
  rw [nsmul_addPrincipal_pow_coefficient D n b a h hh y] at hyzero
  simp only [ha0, Nat.cast_zero, zero_mul, add_zero] at hyzero
  have hbn : (0 : ℚ) < (b * n : ℕ) := by
    exact_mod_cast Nat.mul_pos hb hn
  nlinarith

end Negativity
