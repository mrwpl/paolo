import RationalCurves.JetOrder

/-! Clear both slopes and the factorial polarization. The witness
for the strict curve inequality is independent of the test curve. -/

namespace RationalCurves.Positivity

theorem gap (a : ℤ) (b k q z : ℕ) (t : ℚ) (hb : 0 < b) (hq : 0 < q)
    (h : (a : ℚ) / b < t) (e : ((q * k.factorial : ℕ) : ℚ) * t = z) :
    q * (k.factorial : ℤ) * a < b * (z : ℤ) := by
  have h' := (div_lt_iff₀ (by positivity : (0 : ℚ) < b)).mp h
  have hk := Nat.factorial_pos k
  have d := mul_lt_mul_of_pos_left h' (by positivity : (0 : ℚ) < (q * k.factorial : ℕ))
  rw [← mul_assoc,e,mul_comm (z : ℚ),Nat.cast_mul] at d
  exact_mod_cast d

theorem large (a : ℤ) (b k q z t₀ : ℕ) (hb : 0 < b) (hq : 0 < q) :
    ∃ t ≥ t₀, z < q*t ∧ k.factorial * a < (b : ℤ)*t := by
  let t := t₀ + z + k.factorial * a.toNat + 1
  have ht : t₀ ≤ t ∧ z < t ∧ k.factorial * a.toNat < t := by unfold t; omega
  refine ⟨t,ht.1,lt_of_lt_of_le ht.2.1 (Nat.le_mul_of_pos_left _ hq),?_⟩
  have hp : k.factorial * a.toNat < b*t :=
    lt_of_lt_of_le ht.2.2 (Nat.le_mul_of_pos_left _ hb)
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (show a ≤ (a.toNat : ℤ) by omega)
      (by positivity : (0 : ℤ) ≤ k.factorial)) (by exact_mod_cast hp)

theorem lower_slope (a : ℤ) (b k q z t : ℕ) (x y : ℤ)
    (hb : 0 < b) (ha : 0 ≤ a)
    (hgap : q * (k.factorial : ℤ) * a < b * (z : ℤ))
    (hlarge : z < q*t) (hbig : k.factorial * a < (b : ℤ)*t)
    (hH : 0 ≤ x + t*y)
    (hL : (b*t - k.factorial*a : ℤ) * (q*x + z*y) < x + t*y) :
    (b : ℤ)*x + k.factorial*a*y < 0 ∧ 0 < y ∧ x < 0 := by
  have hn : 0 < (q : ℤ) * t - z := sub_pos.mpr (by exact_mod_cast hlarge)
  have h₁ : 1 ≤ b * (z : ℤ) - q * k.factorial * a := by omega
  have h₂ : (b : ℤ)*x + k.factorial*a*y < 0 := by
    by_contra! hn'
    nlinarith only [hL, mul_le_mul_of_nonneg_right h₁ hH, mul_nonneg hn.le hn']
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hy : 0 < y := by
    by_contra! h
    nlinarith only [mul_nonneg hb'.le hH, h₂, mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hbig.le) h]
  refine ⟨h₂,hy,?_⟩
  by_contra! hx
  exact not_lt_of_ge (by positivity) h₂

end RationalCurves.Positivity
