import RationalCurves.JetAlgebra.ExponentSeries
import RationalCurves.JetAlgebra.CurveDegrees
import RationalCurves.JetAlgebra.PoleSums

/-! The three convergent series for the actual jet weight bundles R_m.
The rank is the monomial count, and the degree is the exact determinant
degree established before summing. These are HasSum statements, including
summability for every 0 ≤ z < 1; no boundary convergence is asserted.
-/

open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem jet_degreeWeightPole (k : ℕ) [NeZero k] (z : ℝ) :
    degreeWeightPole (Weights.jet k) z = degreePole k z := by
  simp only [degreeWeightPole,Weights.jet,degreePole]
  rw [← Fin.sum_univ_eq_sum_range]

theorem jet_rankWeightPole (k : ℕ) [NeZero k] (z : ℝ) :
    rankWeightPole (Weights.jet k) z = rankPole k z := by
  simp only [rankWeightPole,Weights.jet,rankPole]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [← Fin.sum_univ_eq_sum_range]

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme) (k : ℕ) [NeZero k]

theorem fullJet_rank_series {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => ((fullJetVectorBundle X C f k m).rank : ℝ)*z^m)
      (rankSeriesValue (Weights.jet k) (fullJetDimension X + 1) z) :=
  hasSum_rank_coefficients (Weights.jet k) (fullJetDimension X + 1) hz hz1

theorem fullJet_weighted_rank_series {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (m : ℝ)*((fullJetVectorBundle X C f k m).rank : ℝ)*z^m)
      (rankSeriesValue (Weights.jet k) (fullJetDimension X + 1) z *
        (fullJetDimension X + 1) * rankPole k z) := by
  rw [← jet_rankWeightPole k]
  simpa only [fullJetVectorBundle,Nat.cast_add,Nat.cast_one] using
    hasSum_weighted_rank_coefficients (Weights.jet k) (fullJetDimension X + 1) hz hz1

theorem fullJet_degree_series {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => (VectorBundle.degree (fullJetVectorBundle X C f k m) : ℝ)*z^m)
      (-(VectorBundle.degree (fullConeVectorBundle X C f) : ℝ) *
        rankSeriesValue (Weights.jet k) (fullJetDimension X + 1) z * degreePole k z) := by
  have h := (hasSum_exponent_coefficients (Weights.jet k) (r := fullJetDimension X + 1)
    hz hz1).mul_left (-(VectorBundle.degree (fullConeVectorBundle X C f) : ℝ))
  convert! h using 1
  · funext m
    rw [fullJet_degree]
    push_cast
    ring
  · rw [jet_degreeWeightPole]
    ring

end
end RationalCurves.JetAlgebra
