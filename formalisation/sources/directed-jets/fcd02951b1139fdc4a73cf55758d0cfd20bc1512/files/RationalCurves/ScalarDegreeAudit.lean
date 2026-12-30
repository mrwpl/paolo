import RationalCurves.ScalarTwist

/-! Version 13, lines 93, 135–140 and 435. The total exponent,
the dimension of the monomial space and the harmonic sum are
expanded independently of the limit and slope lemmas. -/

open Filter Topology
namespace RationalCurves

theorem scalar_degree_expanded {k r : ℕ} [NeZero k] [NeZero r] (W : Weights k) :
    (∀ m : ℕ, r * W.exponent r m =
      ∑ M : W.Mon r m, ∑ x : Fin k × Fin r, M.exp x) ∧
    Tendsto (fun m : ℕ => (W.exponent r m : ℝ) /
      (m * (Fintype.card (W.Mon r m) : ℝ)))
      atTop (𝓝 (1 / (r * (k : ℝ)) * ∑ q : Fin k, (1 : ℝ) / W.w q)) :=
  ⟨fun m => W.exponent_from_scalars r m, W.scalar_limit r⟩

#check scalar_degree_expanded
#check Weights.scalar_strict_twist
#print axioms Weights.exponent_from_scalars
#print axioms Weights.degree_mean
#print axioms Weights.degree_mean_bound
#print axioms Weights.scalar_exponent_bound
#print axioms Weights.scalar_ratio_bound
#print axioms Weights.scalar_limit
#print axioms Weights.scalar_strict_twist
#print axioms scalar_degree_expanded

end RationalCurves
