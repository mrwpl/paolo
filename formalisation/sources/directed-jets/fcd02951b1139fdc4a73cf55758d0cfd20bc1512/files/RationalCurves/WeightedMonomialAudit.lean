import RationalCurves.WeightedMonomialLimit

/-!
# Statement audit of the numerical pilot

Expand the quotient and remainder as Euclidean operations, the average as
the raw finite sum divided by cardinality, and the constant as the sum of
the fractions. This contract does not assert a result about line bundles.
-/

open Filter Topology
namespace RationalCurves.Weights
noncomputable section
variable {k : ℕ} [NeZero k] (W : Weights k) (r : ℕ)

def SwapStatement (m : ℕ) (x y : Fin k × Fin r) : Prop :=
  ∃ σ : Equiv.Perm (W.Mon r m), Function.Involutive σ ∧
    ∀ (M : W.Mon r m) (z : Fin k × Fin r),
      (∑ t, W.w t.1 * (σ M).exp t) = m ∧
      (σ M).exp z / (Finset.univ.lcm W.w / W.w z.1) =
        M.exp (Equiv.swap x y z) / (Finset.univ.lcm W.w / W.w (Equiv.swap x y z).1) ∧
      (σ M).exp z % (Finset.univ.lcm W.w / W.w z.1) =
        M.exp z % (Finset.univ.lcm W.w / W.w z.1)

theorem swap_checked (m : ℕ) (x y : Fin k × Fin r) : W.SwapStatement r m x y :=
  ⟨W.swapQuotients x y, W.swap_twice x y, fun M z =>
    ⟨(W.swapQuotients x y M).total, W.quotient_move (Equiv.swap x y) M z,
      W.remainder_move (Equiv.swap x y) M z⟩⟩

theorem average_checked (m : ℕ) (x y : Fin k × Fin r) :
    (∑ M : W.Mon r m, ((M.exp x / (Finset.univ.lcm W.w / W.w x.1) : ℕ) : ℝ)) /
        Fintype.card (W.Mon r m) =
    (∑ M : W.Mon r m, ((M.exp y / (Finset.univ.lcm W.w / W.w y.1) : ℕ) : ℝ)) /
        Fintype.card (W.Mon r m) :=
  W.quotient_average m x y

variable [NeZero r]

theorem estimates_checked (m : ℕ) :
    0 < Fintype.card (W.Mon r m) ∧
    r * W.exponent r m = ∑ M : W.Mon r m, ∑ t : Fin k × Fin r, M.exp t ∧
    (∀ x : Fin k × Fin r,
      |(∑ M : W.Mon r m, (M.exp x : ℝ)) / Fintype.card (W.Mon r m) -
        m / (r * (k : ℝ) * W.w x.1)| ≤ ((Finset.univ.lcm W.w : ℕ) : ℝ) / W.w x.1) ∧
    |(W.exponent r m : ℝ) / Fintype.card (W.Mon r m) -
       m / (r * (k : ℝ)) * ∑ q : Fin k, (1 : ℝ) / W.w q| ≤
       ∑ q : Fin k, ((Finset.univ.lcm W.w : ℕ) : ℝ) / W.w q :=
  ⟨W.count_pos r m, W.mul_exponent r m, W.meanExp_bound m, W.exponent_bound r m⟩

theorem limit_checked :
    Tendsto (fun m : ℕ =>
      ((∑ M : W.Mon r m, ∑ q : Fin k, M.exp (q, (0 : Fin r)) : ℕ) : ℝ) /
        (m * (Fintype.card (W.Mon r m) : ℝ))) atTop
      (𝓝 (1 / (r * (k : ℝ)) * ∑ q : Fin k, (1 : ℝ) / W.w q)) :=
  W.exponent_limit r

#check @mul_exponent
#check @quotient_average
#check @average_identity
#check @meanExp_bound
#check @exponent_bound
#check @exponent_limit
#check @jet_limit
#print axioms count_pos
#print axioms mul_exponent
#print axioms split_exp
#print axioms rem_lt
#print axioms swap_twice
#print axioms quotient_average
#print axioms average_identity
#print axioms remainder_sum_bounds
#print axioms meanExp_bound
#print axioms exponent_bound
#print axioms ratio_bound
#print axioms exponent_limit
#print axioms jet_limit
#print axioms swap_checked
#print axioms average_checked
#print axioms estimates_checked
#print axioms limit_checked

end
end RationalCurves.Weights
