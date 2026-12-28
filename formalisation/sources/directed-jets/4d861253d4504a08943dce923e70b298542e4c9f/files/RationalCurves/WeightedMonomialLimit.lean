import RationalCurves.WeightedMonomialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The limit of the weighted exponent

Version 13, lines 78–81 and 135–140. The same integer that occurs in
r cₘ = ∑ deg M is used throughout. The explicit error bound works at
m = 0 too; only the final division uses positivity of m.
-/

open Filter Topology

namespace RationalCurves.Weights
noncomputable section

variable {k : ℕ} [NeZero k] (W : Weights k)

def reciprocalSum : ℝ := ∑ q : Fin k, (1 : ℝ) / W.w q

def errorBound : ℝ := ∑ q : Fin k, (W.period : ℝ) / W.w q

variable (r : ℕ) [NeZero r]

theorem exponent_mean (m : ℕ) :
    (W.exponent r m : ℝ) / W.count r m =
      ∑ q : Fin k, W.meanExp m (q, (0 : Fin r)) := by
  unfold exponent column meanExp average
  push_cast
  rw [Finset.sum_comm, Finset.sum_div]

/-- The error in cₘ/nₘ is bounded by ∑ L/w_q, with no m-dependence. -/
theorem exponent_bound (m : ℕ) :
    |(W.exponent r m : ℝ) / W.count r m -
       m / (r * (k : ℝ)) * W.reciprocalSum| ≤ W.errorBound := by
  rw [W.exponent_mean, reciprocalSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun q _ => ?_
  rw [mul_one_div, ← div_mul_eq_div_div]
  exact W.meanExp_bound m (q, (0 : Fin r))

theorem ratio_bound {m : ℕ} (hm : 0 < m) :
    |(W.exponent r m : ℝ) / (m * (W.count r m : ℝ)) -
      1 / (r * (k : ℝ)) * W.reciprocalSum| ≤ W.errorBound / m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have e : (W.exponent r m : ℝ) / (m * (W.count r m : ℝ)) -
      1 / (r * (k : ℝ)) * W.reciprocalSum =
      ((W.exponent r m : ℝ) / W.count r m - m / (r * (k : ℝ)) * W.reciprocalSum) / m := by
    rw [sub_div, div_mul_eq_div_div_swap]
    congr 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_right_comm,
      mul_div_cancel_left₀ _ hm'.ne', one_mul]
  rw [e, abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right (W.exponent_bound r m) hm'.le

theorem exponent_limit :
    Tendsto (fun m : ℕ => (W.exponent r m : ℝ) / (m * (W.count r m : ℝ)))
      atTop (𝓝 (1 / (r * (k : ℝ)) * W.reciprocalSum)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat W.errorBound) (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Real.dist_eq]
  exact W.ratio_bound r hm

/-- The actual weights on the jet blocks, numbered from zero here. -/
def jet (k : ℕ) [NeZero k] : Weights k where
  w q := q.val + 1
  pos _ := Nat.succ_pos _
  first := rfl

theorem jet_limit (k : ℕ) [NeZero k] :
    Tendsto (fun m : ℕ => ((jet k).exponent r m : ℝ) / (m * ((jet k).count r m : ℝ)))
      atTop (𝓝 (1 / (r * (k : ℝ)) * ∑ q : Fin k, (1 : ℝ) / (q.val + 1))) := by
  simpa [reciprocalSum, jet] using (jet k).exponent_limit r

end
end RationalCurves.Weights
