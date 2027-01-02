import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-! Work with the actual integer dimensions for all sufficiently
large twists. No Hilbert polynomial has to be chosen. -/

open Filter
namespace RationalCurves.Positivity
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

abbrev Tail := Filter.Germ (atTop : Filter ℕ) ℤ
abbrev tailOf (f : ℕ → ℤ) : Tail := Filter.Germ.ofFun f

def fixed : ℤ →+ Tail where
  toFun a := tailOf fun _ => a
  map_zero' := rfl
  map_add' _ _ := rfl

def shift : Tail →+ Tail where
  toFun f := f.compTendsto (fun n => n+1) (tendsto_add_atTop_nat 1)
  map_zero' := rfl
  map_add' f g := by
    induction f using Germ.inductionOn <;> induction g using Germ.inductionOn <;> rfl

theorem shift_mul (f g : Tail) : shift (f*g) = shift f * shift g := by
  induction f using Germ.inductionOn <;> induction g using Germ.inductionOn <;> rfl

theorem shift_fixed (a : ℤ) : shift (fixed a) = fixed a := rfl

def diff : Tail →+ Tail := shift - AddMonoidHom.id Tail

theorem diff_apply (f : Tail) : diff f = shift f - f := rfl

theorem diff_fixed (a : ℤ) : diff (fixed a) = 0 := sub_self (fixed a)

def iter : ℕ → Tail →+ Tail
  | 0 => AddMonoidHom.id Tail
  | n+1 => diff.comp (iter n)

theorem iter_zero (f : Tail) : iter 0 f = f := rfl

theorem iter_succ (n : ℕ) (f : Tail) : iter (n+1) f = diff (iter n f) := rfl

theorem iter_right (n : ℕ) (f : Tail) : iter (n+1) f = iter n (diff f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ,ih,← iter_succ]

end
end RationalCurves.Positivity
