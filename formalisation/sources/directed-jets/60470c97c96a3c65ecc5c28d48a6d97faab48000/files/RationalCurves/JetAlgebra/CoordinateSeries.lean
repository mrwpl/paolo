import RationalCurves.JetAlgebra.WeightedRankSeries

/-! The total exponent series for an actual variable of a given weight.
The marked geometric factor is summed as n t^n; every other factor is
geometric. Absolute nonnegative summability permits grouping by weight.
-/

namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k r : ℕ} [NeZero k] (W : Weights k)

def coordinateSum (m : ℕ) (x : Weights.Index k r) : ℕ :=
  ∑ a : W.Mon r m, a.exp x

theorem hasSum_coordinate_arrays (x : Weights.Index k r) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun a : Weights.Index k r → ℕ => (a x : ℝ) * z^(W.weight a))
      (rankSeriesValue W r z * (z^(W.w x.1)/(1-z^(W.w x.1)))) := by
  classical
  have hn (y : Weights.Index k r) : ‖z^(W.w y.1)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
    exact pow_lt_one₀ hz hz1 (W.pos y.1).ne'
  have hs (y : Weights.Index k r) :
      HasSum (fun n : ℕ => (if y=x then (n : ℝ) else 1) * (z^(W.w y.1))^n)
        ((1-z^(W.w y.1))⁻¹ * (if y=x then z^(W.w x.1)/(1-z^(W.w x.1)) else 1)) := by
    by_cases hy : y=x
    · subst y
      have h := hasSum_coe_mul_geometric_of_norm_lt_one (hn x)
      convert! h using 1
      · simp
      · simp only [ite_true,inv_mul_eq_div,div_div,pow_two]
    · simpa only [if_neg hy,one_mul,mul_one] using hasSum_geometric_of_norm_lt_one (hn y)
  have h := hasSum_fintype_product
    (fun y : Weights.Index k r => fun n : ℕ =>
      (if y=x then (n : ℝ) else 1) * (z^(W.w y.1))^n)
    (fun y : Weights.Index k r =>
      (1-z^(W.w y.1))⁻¹ * (if y=x then z^(W.w x.1)/(1-z^(W.w x.1)) else 1))
    (fun y n => mul_nonneg (by split_ifs <;> positivity) (pow_nonneg (pow_nonneg hz _) _)) hs
  convert! h using 1
  · funext a
    rw [Finset.prod_mul_distrib]
    have hp : (∏ i : Weights.Index k r, if i=x then (a i : ℝ) else 1) = (a x : ℝ) := by simp
    rw [hp]
    simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,Weights.weight]
  · rw [Finset.prod_mul_distrib]
    simp [Fintype.prod_prod_type,rankSeriesValue]

theorem coordinate_fiber_sum (x : Weights.Index k r) (m : ℕ) (z : ℝ) :
    (∑' a : {a : Weights.Index k r → ℕ // W.weight a = m},
      (a.val x : ℝ) * z^(W.weight a.val)) = (coordinateSum W m x : ℝ) * z^m := by
  classical
  have he := (monomialFiberEquiv W r m).tsum_eq
    (fun a : {a : Weights.Index k r → ℕ // W.weight a = m} => (a.val x : ℝ) * z^(W.weight a.val))
  rw [← he]
  change (∑' a : W.Mon r m, (a.exp x : ℝ) * z^(W.weight a.exp)) = _
  simp only [Weights.Mon.total,tsum_fintype,coordinateSum,Nat.cast_sum,Finset.sum_mul]

theorem hasSum_coordinate_coefficients (x : Weights.Index k r) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (coordinateSum W m x : ℝ) * z^m)
      (rankSeriesValue W r z * (z^(W.w x.1)/(1-z^(W.w x.1)))) := by
  have h := (hasSum_coordinate_arrays W x hz hz1).tsum_fiberwise W.weight
  convert! h using 1
  funext m
  exact (coordinate_fiber_sum W x m z).symm

end
end RationalCurves.JetAlgebra
