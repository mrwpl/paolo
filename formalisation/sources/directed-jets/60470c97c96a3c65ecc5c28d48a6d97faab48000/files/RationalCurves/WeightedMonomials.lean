import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.OfMap
import Mathlib.Logic.Equiv.Basic

/-!
# Monomial indices and the integer in the determinant formula

Version 13, lines 58–96. A monomial is an actual array of exponents. The
first variable supplies a point in every weight, even weight zero.
The column sum below is integral before passing to averages.
-/

namespace RationalCurves

/-- The manuscript's block weights, with the first block numbered zero. -/
structure Weights (k : ℕ) [NeZero k] where
  w : Fin k → ℕ
  pos : ∀ q, 0 < w q
  first : w 0 = 1

namespace Weights

variable {k r m : ℕ} [NeZero k] (W : Weights k)

abbrev Index (k r : ℕ) := Fin k × Fin r

def weight (e : Index k r → ℕ) : ℕ := ∑ x, W.w x.1 * e x

@[ext] structure Mon (r m : ℕ) where
  exp : Index k r → ℕ
  total : W.weight exp = m

theorem exp_le (M : W.Mon r m) (x : Index k r) : M.exp x ≤ m := by
  calc
    M.exp x ≤ W.w x.1 * M.exp x := Nat.le_mul_of_pos_left _ (W.pos _)
    _ ≤ W.weight M.exp := Finset.single_le_sum (f := fun y : Index k r => W.w y.1 * M.exp y)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    _ = m := M.total

noncomputable instance finiteMon (r m : ℕ) : Fintype (W.Mon r m) :=
  Fintype.ofInjective
    (fun M : W.Mon r m => fun x => (⟨M.exp x, Nat.lt_succ_of_le (W.exp_le M x)⟩ : Fin (m+1)))
    (by
      intro M N h
      apply Mon.ext
      funext x
      exact congrArg Fin.val (congrFun h x))

noncomputable def count (r m : ℕ) : ℕ := Fintype.card (W.Mon r m)

def pureFirst (r m : ℕ) [NeZero r] : W.Mon r m where
  exp x := if x = (0, 0) then m else 0
  total := by simp [weight, mul_ite, W.first]

theorem count_pos (r m : ℕ) [NeZero r] : 0 < W.count r m :=
  Fintype.card_pos_iff.mpr ⟨W.pureFirst r m⟩

def degree (M : W.Mon r m) : ℕ := ∑ x, M.exp x

/-- Relabel columns simultaneously in all blocks. This is different from
the quotient swap across possibly different weights used in the limit. -/
def columns (p : Equiv.Perm (Fin r)) (M : W.Mon r m) : W.Mon r m where
  exp x := M.exp (x.1, p x.2)
  total := by
    let e := Equiv.prodCongr (Equiv.refl (Fin k)) p
    exact (e.sum_comp (fun x => W.w x.1 * M.exp x)).trans M.total

def columnEquiv (m : ℕ) (p : Equiv.Perm (Fin r)) : Equiv.Perm (W.Mon r m) where
  toFun := W.columns p
  invFun := W.columns p.symm
  left_inv M := by ext x; simp [columns]
  right_inv M := by ext x; simp [columns]

noncomputable def column (m : ℕ) (i : Fin r) : ℕ :=
  ∑ M : W.Mon r m, ∑ q : Fin k, M.exp (q, i)

/-- An integer candidate for the exponent of the dual determinant. -/
noncomputable def exponent (r m : ℕ) [NeZero r] : ℕ := W.column m (0 : Fin r)

theorem column_eq (m : ℕ) [NeZero r] (i : Fin r) : W.column m i = W.exponent r m := by
  have h := Equiv.sum_comp (W.columnEquiv m (Equiv.swap (0 : Fin r) i))
    (fun M : W.Mon r m => ∑ q : Fin k, M.exp (q, 0))
  simpa [columnEquiv, columns, exponent, column] using h

/-- The integer identity of line 76. No division or divisibility premise. -/
theorem mul_exponent (r m : ℕ) [NeZero r] :
    r * W.exponent r m = ∑ M : W.Mon r m, W.degree M := by
  calc
    _ = ∑ i : Fin r, W.column m i := by simp [W.column_eq]
    _ = ∑ M : W.Mon r m, W.degree M := by
      unfold column
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun M _ => (Fintype.sum_prod_type_right M.exp).symm

end Weights
end RationalCurves
