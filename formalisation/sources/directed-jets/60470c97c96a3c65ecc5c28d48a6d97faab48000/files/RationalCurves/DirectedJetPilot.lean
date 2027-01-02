import RationalCurves.WeightedDeterminantLine
import RationalCurves.DirectedJetDeterminants
import RationalCurves.HarmonicSlope
import RationalCurves.RadialOverlaps
import RationalCurves.PolynomialRealisation
import RationalCurves.JetIdeal
import RationalCurves.EtaleChartUniversal
import RationalCurves.ChartLinearisation

/-!
# Version 13 directed-jet pilot

This is the local free-module and numerical content of the weighted
lemma. The exponent computed using the scalar character is the same
integer that appears in the quotient-swap estimate. Arbitrary positive
weights with first weight one are allowed. The sheaf comparison and
the global directed rational curve theorem are separate obligations.
-/

open Module Filter Topology
open scoped Classical TensorProduct
namespace RationalCurves.Weights
noncomputable section

variable {k r : ℕ} [NeZero k] [NeZero r] (W : Weights k)
  {R T : Type*} [CommRing R] [Nontrivial R] [AddCommGroup T] [Module R T]

theorem weighted_pilot (b : Basis (Fin r) R T) :
    (∀ m : ℕ,
      0 < W.count r m ∧
      Module.finrank R (W.polynomialBundleFibre m R T) = W.count r m ∧
      r * W.exponent r m = ∑ M : W.Mon r m, W.degree M ∧
      (∃ e : (⋀[R]^(W.count r m) (W.polynomialBundleFibre m R T)) ≃ₗ[R]
          (⨂[R] _ : Fin (W.exponent r m), Dual R (⋀[R]^r T)),
        ∀ c : Basis (Fin r) R T, W.determinantLine m c = e) ∧
      |(W.exponent r m : ℝ) / W.count r m - m / (r * (k : ℝ)) * W.reciprocalSum| ≤
        ∑ q : Fin k, ((Finset.univ.lcm W.w : ℕ) : ℝ) / W.w q) ∧
    Tendsto (fun m : ℕ => (W.exponent r m : ℝ) / (m * (W.count r m : ℝ)))
      atTop (𝓝 (1 / (r * (k : ℝ)) * ∑ q : Fin k, (1 : ℝ) / W.w q)) :=
  ⟨fun m => ⟨W.count_pos r m, W.tensor_rank m b, W.exponent_from_scalars r m,
    ⟨W.determinantLine m b, fun c => W.determinantLine_independent m c b⟩,
    W.exponent_bound r m⟩, W.exponent_limit r⟩

#check @weighted_pilot
#print axioms weighted_pilot

end
end RationalCurves.Weights
