import RationalCurves.SectionGrowth

/-! A strict degree margin against dimension makes the leading
difference positive even after subtracting n+1 restriction costs. -/

open Filter
namespace RationalCurves.Positivity
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem Growth.positive {b : ℤ} {d : ℕ} {u v : Tail}
    (h : Growth b d u v) (hb : (d : ℤ) < b) : 1 ≤ u - ticks*v := by
  have hzero := h.lower.2
  obtain ⟨a,c,hu,hv,ha,hc,he,hc0⟩ := h
  apply positive_of_iter d
  rw [map_sub,hu]
  have cost : iter d (ticks*v) = fixed (d • c) := by
    cases d with
    | zero =>
      rw [iter_zero] at hzero
      rw [iter_zero,hzero,mul_zero,zero_smul,map_zero]
    | succ d =>
      rw [iter_ticks,hzero,mul_zero,zero_add,show iter d v = fixed c from hv,
        shift_fixed,map_nsmul]
  rw [cost,← map_sub]
  have hpos : 1 ≤ a - d • c := by
    rw [nsmul_eq_mul]
    rcases hc.eq_or_lt with rfl|hpos
    · rw [mul_zero]; omega
    · have := mul_lt_mul_of_pos_right hb hpos; omega
  exact Germ.const_le hpos

theorem positive_tail {b : ℤ} {d : ℕ} (u v : ℕ → ℤ)
    (h : Growth b d (tailOf u) (tailOf v)) (hb : (d : ℤ) < b) :
    ∃ N : ℕ, ∀ n ≥ N, ((n:ℤ)+1)*v n < u n := by
  have hl : ∀ᶠ n in atTop, 1 ≤ u n - ((n:ℤ)+1)*v n := h.positive hb
  exact eventually_atTop.mp (hl.mono fun n hn => by omega)

end
end RationalCurves.Positivity
