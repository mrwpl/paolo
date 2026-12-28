import RationalCurves.SectionTails

/-! Repeated differences of (n+1) v(n), the total cost of removing
n+1 copies of the comparison divisor. -/

open Filter
namespace RationalCurves.Positivity
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def ticks : Tail := tailOf fun n => (n : ℤ) + 1

theorem shift_ticks : shift ticks = ticks + 1 := by
  change tailOf (fun n => ((n+1 : ℕ) : ℤ) + 1) = tailOf (fun n => (n : ℤ)+1+1)
  simp

theorem diff_ticks (v : Tail) : diff (ticks*v) = ticks*diff v + shift v := by
  rw [diff_apply,shift_mul,shift_ticks,diff_apply]
  ring

theorem diff_shift (v : Tail) : diff (shift v) = shift (diff v) := by
  rw [diff_apply,diff_apply,map_sub]

theorem iter_ticks (d : ℕ) (v : Tail) :
    iter (d+1) (ticks*v) = ticks*iter (d+1) v + (d+1) • shift (iter d v) := by
  induction d with
  | zero => rw [iter_succ,iter_zero,iter_succ,iter_zero,Nat.zero_add,one_nsmul,diff_ticks]
  | succ d ih =>
    rw [iter_succ,ih,map_add,diff_ticks,map_nsmul,diff_shift,← iter_succ,← iter_succ]
    rw [add_assoc,succ_nsmul' _ (d+1)]

theorem positive_of_difference (f : Tail) (h : (1 : Tail) ≤ diff f) : 1 ≤ f := by
  induction f using Germ.inductionOn with
  | h g =>
    change ∀ᶠ n in atTop, (1 : ℤ) ≤ g (n+1) - g n at h
    change ∀ᶠ n in atTop, (1 : ℤ) ≤ g n
    obtain ⟨r,hr⟩ := eventually_atTop.mp h
    have hn : ∀ i : ℕ, g r + i ≤ g (r+i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc]
        have := hr (r+i) (by omega)
        omega
    refine eventually_atTop.mpr ⟨r+(-g r).toNat+1,fun n h => ?_⟩
    have hi := hn (n-r)
    rw [Nat.add_sub_of_le (by omega : r ≤ n)] at hi
    omega

theorem positive_of_iter (d : ℕ) (f : Tail) (h : (1 : Tail) ≤ iter d f) : 1 ≤ f := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih (positive_of_difference _ h)

end
end RationalCurves.Positivity
