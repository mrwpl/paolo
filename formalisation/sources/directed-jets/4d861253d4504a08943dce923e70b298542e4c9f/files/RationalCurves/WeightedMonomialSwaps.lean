import RationalCurves.WeightedMonomials
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Real.Basic

/-!
# Swapping quotients while keeping the remainders fixed

Version 13, lines 96–126. We use the least common multiple of the weights,
so the quotient units have identical weight even in different blocks.
-/

namespace RationalCurves.Weights
noncomputable section
variable {k r m : ℕ} [NeZero k] (W : Weights k)

def period : ℕ := Finset.univ.lcm W.w

theorem period_pos : 0 < W.period :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun q _ => (W.pos q).ne'))

def step (q : Fin k) : ℕ := W.period / W.w q

theorem weight_step (q : Fin k) : W.w q * W.step q = W.period :=
  Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ q))

theorem step_pos (q : Fin k) : 0 < W.step q := by
  apply Nat.pos_of_ne_zero
  intro h
  exact W.period_pos.ne' (by rw [← W.weight_step q, h, mul_zero])

def quotient (M : W.Mon r m) (x : Index k r) : ℕ := M.exp x / W.step x.1
def remainder (M : W.Mon r m) (x : Index k r) : ℕ := M.exp x % W.step x.1

theorem rem_lt (M : W.Mon r m) (x : Index k r) :
    W.remainder M x < W.step x.1 := Nat.mod_lt _ (W.step_pos _)

theorem split_exp (M : W.Mon r m) (x : Index k r) :
    W.step x.1 * W.quotient M x + W.remainder M x = M.exp x :=
  Nat.div_add_mod _ _

/-- More generally, one may permute all the quotient units. -/
def redistribute (p : Equiv.Perm (Index k r)) (M : W.Mon r m) : W.Mon r m where
  exp x := W.step x.1 * W.quotient M (p x) + W.remainder M x
  total := by
    have move := Equiv.sum_comp p (fun x => W.period * W.quotient M x)
    unfold weight
    simp only [mul_add, ← mul_assoc, W.weight_step, Finset.sum_add_distrib, move]
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ M.total
    unfold weight
    apply Finset.sum_congr rfl
    intro x _
    rw [← W.weight_step x.1, mul_assoc, ← mul_add, W.split_exp]

theorem quotient_move (p : Equiv.Perm (Index k r)) (M : W.Mon r m) (x : Index k r) :
    W.quotient (W.redistribute p M) x = W.quotient M (p x) := by
  change (W.step x.1 * W.quotient M (p x) + W.remainder M x) / W.step x.1 = _
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (W.step_pos _), Nat.div_eq_of_lt (W.rem_lt M x),
    zero_add]

theorem remainder_move (p : Equiv.Perm (Index k r)) (M : W.Mon r m) (x : Index k r) :
    W.remainder (W.redistribute p M) x = W.remainder M x := by
  change (W.step x.1 * W.quotient M (p x) + W.remainder M x) % W.step x.1 = _
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (W.rem_lt M x)]

theorem swap_twice (x y : Index k r) :
    Function.Involutive (W.redistribute (m := m) (Equiv.swap x y)) := by
  intro M
  apply Mon.ext
  funext z
  change W.step z.1 * W.quotient (W.redistribute (Equiv.swap x y) M) (Equiv.swap x y z) +
    W.remainder (W.redistribute (Equiv.swap x y) M) z = M.exp z
  rw [W.quotient_move, W.remainder_move, Equiv.swap_apply_self, W.split_exp]

def swapQuotients (x y : Index k r) : Equiv.Perm (W.Mon r m) :=
  (W.swap_twice x y).toPerm

def average (f : W.Mon r m → ℝ) : ℝ := (∑ M, f M) / W.count r m

/-- In particular the quotient average does not depend on either index. -/
theorem quotient_average (m : ℕ) (x y : Index k r) :
    W.average (fun M : W.Mon r m => W.quotient M x) =
      W.average (fun M : W.Mon r m => W.quotient M y) := by
  unfold average
  congr 1
  rw [← Equiv.sum_comp (W.swapQuotients x y) (fun M : W.Mon r m => (W.quotient M x : ℝ))]
  apply Finset.sum_congr rfl
  intro M _
  change (W.quotient (W.redistribute (Equiv.swap x y) M) x : ℝ) = _
  rw [W.quotient_move, Equiv.swap_apply_left]

end
end RationalCurves.Weights
