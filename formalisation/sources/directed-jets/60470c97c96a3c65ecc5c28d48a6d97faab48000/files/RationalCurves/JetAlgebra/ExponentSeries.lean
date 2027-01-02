import RationalCurves.JetAlgebra.CoordinateSeries

/-! The degree-exponent and weighted-rank generating series.
Both are finite sums of the marked-coordinate series; no derivative
interchange or asymptotic coefficient estimate is assumed.
-/

namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k r : ℕ} [NeZero k] (W : Weights k)

def degreeWeightPole (z : ℝ) : ℝ := ∑ q : Fin k, z^(W.w q)/(1-z^(W.w q))
def rankWeightPole (z : ℝ) : ℝ := ∑ q : Fin k, (W.w q : ℝ)*(z^(W.w q)/(1-z^(W.w q)))

theorem exponent_eq_coordinate_sum [NeZero r] (m : ℕ) :
    W.exponent r m = ∑ q : Fin k, coordinateSum W m (q,(0 : Fin r)) := by
  unfold Weights.exponent Weights.column coordinateSum
  rw [Finset.sum_comm]

theorem hasSum_exponent_coefficients [NeZero r] {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (W.exponent r m : ℝ)*z^m)
      (rankSeriesValue W r z * degreeWeightPole W z) := by
  have h := hasSum_sum (s := (Finset.univ : Finset (Fin k)))
    (fun q _ => hasSum_coordinate_coefficients W (q,(0 : Fin r)) hz hz1)
  convert! h using 1
  · funext m
    rw [exponent_eq_coordinate_sum]
    simp only [Nat.cast_sum,Finset.sum_mul]
  · rw [← Finset.mul_sum]
    rfl

theorem weighted_coordinate_sum (m : ℕ) :
    (∑ x : Weights.Index k r, W.w x.1 * coordinateSum W m x) = m * W.count r m := by
  classical
  calc
    _ = ∑ a : W.Mon r m, ∑ x : Weights.Index k r, W.w x.1 * a.exp x := by
      simp only [coordinateSum,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ _ : W.Mon r m, m := Finset.sum_congr rfl (fun a _ => a.total)
    _ = _ := by simp [Weights.count,Nat.mul_comm]

theorem hasSum_weighted_rank_coefficients (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (m : ℝ) * (W.count r m : ℝ) * z^m)
      (rankSeriesValue W r z * r * rankWeightPole W z) := by
  have h := hasSum_sum (s := (Finset.univ : Finset (Weights.Index k r)))
    (fun x _ => (hasSum_coordinate_coefficients W x hz hz1).mul_left (W.w x.1 : ℝ))
  convert! h using 1
  · funext m
    have hn := congrArg (fun n : ℕ => (n : ℝ)) (weighted_coordinate_sum W (r := r) m)
    push_cast at hn
    have he := congrArg (fun t : ℝ => t*z^m) hn
    simpa only [Finset.sum_mul,mul_assoc] using he.symm
  · symm
    calc
      _ = rankSeriesValue W r z *
          (∑ x : Weights.Index k r, (W.w x.1 : ℝ) * (z^(W.w x.1)/(1-z^(W.w x.1)))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ = _ := by
        simp [Fintype.sum_prod_type,rankWeightPole,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

end
end RationalCurves.JetAlgebra
