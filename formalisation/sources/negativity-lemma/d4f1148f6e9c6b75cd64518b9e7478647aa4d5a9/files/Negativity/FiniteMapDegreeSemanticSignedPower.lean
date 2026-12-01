import Negativity.DegreeOrderPowers

/-! Signed order laws for nonzero rational functions, used when a
Cartier local equation is a unit times an integer uniformizer power. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

theorem schemeOrd_inv
    (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (h : C.functionField) (hh : h ≠ 0) (x : C) :
    C.ord h⁻¹ x = -C.ord h x := by
  have hmul := C.ord_mul hh (inv_ne_zero hh) (x := x)
  rw [mul_inv_cancel₀ hh, schemeOrd_one] at hmul
  omega

theorem schemeOrd_zpow
    (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (h : C.functionField) (hh : h ≠ 0) (n : ℤ) (x : C) :
    C.ord (h ^ n) x = n * C.ord h x := by
  cases n with
  | ofNat m =>
      simpa only [zpow_natCast, Int.ofNat_eq_natCast,
        nsmul_eq_mul] using schemeOrd_pow C h hh m x
  | negSucc m =>
      have hpow := schemeOrd_pow C h hh (m + 1) x
      have hnonzero : h ^ (m + 1) ≠ 0 := pow_ne_zero _ hh
      have hinv := schemeOrd_inv C (h ^ (m + 1)) hnonzero x
      rw [zpow_negSucc, hinv, hpow]
      simp only [Int.negSucc_eq, nsmul_eq_mul, Int.natCast_add, Nat.cast_one]
      ring

end Negativity
