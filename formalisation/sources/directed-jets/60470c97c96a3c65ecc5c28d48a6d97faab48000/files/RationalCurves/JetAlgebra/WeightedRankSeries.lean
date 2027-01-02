import RationalCurves.JetAlgebra.FiniteProductSeries
import RationalCurves.WeightedMonomials

/-! The convergent Hilbert series of the actual finite weighted monomial
index sets used in the cone jet weight bundles. Sum first over all exponent
arrays, then group by weight; unconditional real summability justifies this
regrouping. This does not assume convergence at z = 1.
-/

open scoped BigOperators
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ} [NeZero k] (W : Weights k)

def rankSeriesValue (r : ℕ) (z : ℝ) : ℝ :=
  ∏ q : Fin k, ((1-z^(W.w q))⁻¹)^r

theorem rankSeriesValue_pos (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    0 < rankSeriesValue W r z := by
  apply Finset.prod_pos
  intro q _
  exact pow_pos (inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hz hz1 (W.pos q).ne'))) r

theorem hasSum_weight_arrays (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun a : Weights.Index k r → ℕ => z^(W.weight a)) (rankSeriesValue W r z) := by
  have ht (x : Weights.Index k r) : ‖z^(W.w x.1)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
    exact pow_lt_one₀ hz hz1 (W.pos x.1).ne'
  have h := hasSum_fintype_product
    (fun x : Weights.Index k r => fun n : ℕ => (z^(W.w x.1))^n)
    (fun x : Weights.Index k r => (1-z^(W.w x.1))⁻¹)
    (fun x n => pow_nonneg (pow_nonneg hz _) _) (fun x => hasSum_geometric_of_norm_lt_one (ht x))
  convert! h using 1
  · funext a
    simp only [Weights.weight,← pow_mul,Finset.prod_pow_eq_pow_sum]
  · simp [rankSeriesValue,Fintype.prod_prod_type]

def monomialFiberEquiv (r m : ℕ) :
    W.Mon r m ≃ {a : Weights.Index k r → ℕ // W.weight a = m} where
  toFun a := ⟨a.exp,a.total⟩
  invFun a := ⟨a.val,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weight_fiber_sum (r m : ℕ) (z : ℝ) :
    (∑' a : {a : Weights.Index k r → ℕ // W.weight a = m}, z^(W.weight a.val)) =
      (W.count r m : ℝ) * z^m := by
  classical
  have he := (monomialFiberEquiv W r m).tsum_eq
    (fun a : {a : Weights.Index k r → ℕ // W.weight a = m} => z^(W.weight a.val))
  rw [← he]
  have h : (fun a : W.Mon r m => z^(W.weight a.exp)) = (fun _ : W.Mon r m => z^m) :=
    funext fun a => congrArg (z^·) a.total
  change (∑' a : W.Mon r m, z^(W.weight a.exp)) = _
  rw [h,tsum_fintype]
  simp [Weights.count]

theorem hasSum_rank_coefficients (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (W.count r m : ℝ) * z^m) (rankSeriesValue W r z) := by
  have h := (hasSum_weight_arrays W r hz hz1).tsum_fiberwise W.weight
  convert! h using 1
  funext m
  exact (weight_fiber_sum W r m z).symm

end
end RationalCurves.JetAlgebra
