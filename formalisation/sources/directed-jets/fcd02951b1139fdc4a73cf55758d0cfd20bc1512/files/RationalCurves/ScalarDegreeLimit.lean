import RationalCurves.WeightedCharacters
import RationalCurves.WeightedMonomialLimit

/-!
# The scalar calculation in the slope estimate

Version 13, lines 93 and 129–140. Sum the estimates on all coordinates
of the monomial, then identify the resulting total by applying the
determinant character to a scalar matrix. This computes the limit
without choosing a column of exponents.
-/

open Filter Topology

namespace RationalCurves.Weights
noncomputable section

variable {k : ℕ} [NeZero k] (W : Weights k) (r : ℕ) [NeZero r]

omit [NeZero r] in
theorem degree_mean (m : ℕ) :
    ((∑ M : W.Mon r m, W.degree M : ℕ) : ℝ) / W.count r m =
      ∑ i : Fin r, ∑ q : Fin k, W.meanExp m (q,i) := by
  unfold degree meanExp average
  push_cast
  rw [Finset.sum_comm, Finset.sum_div, Fintype.sum_prod_type_right]

theorem degree_mean_bound (m : ℕ) :
    |((∑ M : W.Mon r m, W.degree M : ℕ) : ℝ) / W.count r m -
      r * (m / (r * (k : ℝ)) * W.reciprocalSum)| ≤ r * W.errorBound := by
  have he (x : ℝ) : (r : ℝ) * x = ∑ _i : Fin r, x := by simp
  rw [W.degree_mean, he (_ * W.reciprocalSum), he W.errorBound, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [reciprocalSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun q _ => ?_
  rw [mul_one_div, ← div_mul_eq_div_div]
  exact W.meanExp_bound m (q,i)

theorem scalar_exponent_bound (m : ℕ) :
    |(W.exponent r m : ℝ) / W.count r m -
       m / (r * (k : ℝ)) * W.reciprocalSum| ≤ W.errorBound := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  have h := W.degree_mean_bound r m
  rw [← W.exponent_from_scalars r m, Nat.cast_mul, mul_div_assoc,
    ← mul_sub, abs_mul, abs_of_pos hr] at h
  exact le_of_mul_le_mul_left h hr

theorem scalar_ratio_bound {m : ℕ} (hm : 0 < m) :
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
  exact div_le_div_of_nonneg_right (W.scalar_exponent_bound r m) hm'.le

theorem scalar_limit :
    Tendsto (fun m : ℕ => (W.exponent r m : ℝ) / (m * (W.count r m : ℝ)))
      atTop (𝓝 (1 / (r * (k : ℝ)) * W.reciprocalSum)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat W.errorBound) (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Real.dist_eq]
  exact W.scalar_ratio_bound r hm

end
end RationalCurves.Weights
