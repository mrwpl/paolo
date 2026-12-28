import RationalCurves.WeightedMonomialSwaps
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bounded remainders in the weighted-monomial lemma

Version 13, lines 129–138. We keep the remainder sum in the averaged
weight identity and then bound it independently of the weight m.
-/

namespace RationalCurves.Weights
noncomputable section

variable {k r m : ℕ} [NeZero k] (W : Weights k)

def meanExp (m : ℕ) (x : Index k r) : ℝ :=
  W.average fun M : W.Mon r m => M.exp x

def meanRem (m : ℕ) (x : Index k r) : ℝ :=
  W.average fun M : W.Mon r m => W.remainder M x

variable [NeZero r]

def alpha (r m : ℕ) [NeZero r] : ℝ :=
  W.average fun M : W.Mon r m => W.quotient M (0, 0)

theorem real_count_pos (r m : ℕ) [NeZero r] : (0 : ℝ) < W.count r m :=
  by exact_mod_cast W.count_pos r m

theorem average_const (r m : ℕ) [NeZero r] (a : ℝ) :
    W.average (fun _ : W.Mon r m => a) = a := by
  have hn := W.real_count_pos r m
  unfold average
  rw [div_eq_iff hn.ne']
  simp [count, mul_comm]

theorem average_le {f : W.Mon r m → ℝ} {a : ℝ} (h : ∀ M, f M ≤ a) :
    W.average f ≤ a := by
  refine le_trans ?_ (W.average_const r m a).le
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun M _ => h M)
    (W.real_count_pos r m).le

theorem meanRem_bounds (m : ℕ) (x : Index k r) :
    0 ≤ W.meanRem m x ∧ W.meanRem m x ≤ W.step x.1 := by
  constructor
  · unfold meanRem average
    positivity
  · exact W.average_le fun M => by exact_mod_cast (W.rem_lt M x).le

theorem weighted_meanExp (m : ℕ) (x : Index k r) :
    (W.w x.1 : ℝ) * W.meanExp m x =
      W.period * W.alpha r m + W.w x.1 * W.meanRem m x := by
  unfold meanExp alpha meanRem
  rw [← W.quotient_average m x (0, 0)]
  unfold average
  simp only [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  exact_mod_cast (show W.w x.1 * M.exp x =
      W.period * W.quotient M x + W.w x.1 * W.remainder M x by
    rw [← W.weight_step x.1, mul_assoc, ← mul_add, W.split_exp])

theorem mean_weight (r m : ℕ) [NeZero r] :
    (m : ℝ) = ∑ x : Index k r, (W.w x.1 : ℝ) * W.meanExp m x := by
  refine (W.average_const r m (m : ℝ)).symm.trans ?_
  unfold meanExp average
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  exact_mod_cast M.total.symm

/-- The exact equality behind the first O(1) on line 131. -/
theorem average_identity (r m : ℕ) [NeZero r] :
    (m : ℝ) = (r * (k : ℝ)) * (W.period * W.alpha r m) +
      ∑ x : Index k r, (W.w x.1 : ℝ) * W.meanRem m x := by
  refine (W.mean_weight r m).trans ?_
  simp only [W.weighted_meanExp, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Index, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem rem_contribution (m : ℕ) (x : Index k r) :
    0 ≤ (W.w x.1 : ℝ) * W.meanRem m x ∧
    (W.w x.1 : ℝ) * W.meanRem m x ≤ W.period := by
  obtain ⟨h, h'⟩ := W.meanRem_bounds m x
  refine ⟨mul_nonneg (by positivity) h, ?_⟩
  exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (W.w x.1))).trans_eq
    (by exact_mod_cast W.weight_step x.1)

theorem remainder_sum_bounds (r m : ℕ) [NeZero r] :
    0 ≤ ∑ x : Index k r, (W.w x.1 : ℝ) * W.meanRem m x ∧
    ∑ x : Index k r, (W.w x.1 : ℝ) * W.meanRem m x ≤ r * (k : ℝ) * W.period := by
  refine ⟨Finset.sum_nonneg fun x _ => (W.rem_contribution m x).1, ?_⟩
  calc
    _ ≤ ∑ _ : Index k r, (W.period : ℝ) :=
      Finset.sum_le_sum fun x _ => (W.rem_contribution m x).2
    _ = _ := by simp [Index, mul_comm]

/-- Every weighted coordinate differs from the common main term m/(rk)
by at most L, because both its own error and the mean error lie in [0,L]. -/
theorem meanExp_bound (m : ℕ) (x : Index k r) :
    |W.meanExp m x - (m : ℝ) / (r * (k : ℝ) * W.w x.1)| ≤
      (W.period : ℝ) / W.w x.1 := by
  have h := W.average_identity r m
  have hw : 0 < (W.w x.1 : ℝ) := by exact_mod_cast W.pos _
  have hrk : 0 < r * (k : ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos r) (NeZero.pos k)
  obtain ⟨h₀,h₁⟩ := W.remainder_sum_bounds r m
  have hlo : W.period * W.alpha r m ≤ (m : ℝ) / (r * (k : ℝ)) := by
    apply (le_div_iff₀ hrk).mpr
    linarith only [h, h₀]
  have hhi : (m : ℝ) / (r * (k : ℝ)) ≤ W.period * W.alpha r m + W.period := by
    apply (div_le_iff₀ hrk).mpr
    linarith only [h, h₁]
  obtain ⟨hx,hy⟩ := W.rem_contribution m x
  rw [div_mul_eq_div_div, le_div_iff₀ hw, ← abs_of_pos hw, ← abs_mul]
  rw [abs_of_pos hw, sub_mul, div_mul_cancel₀ _ hw.ne']
  exact abs_le.mpr ⟨by linarith only [W.weighted_meanExp m x, hx, hhi],
    by linarith only [W.weighted_meanExp m x, hy, hlo]⟩

end
end RationalCurves.Weights
