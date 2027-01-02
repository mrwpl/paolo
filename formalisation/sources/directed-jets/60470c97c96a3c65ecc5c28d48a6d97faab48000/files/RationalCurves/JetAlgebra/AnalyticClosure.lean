import RationalCurves.JetAlgebra.JetSeries
import RationalCurves.JetAlgebra.PoleObstruction

/-! Sum the manuscript's coefficientwise filtration bound and obtain the
actual pole inequality. The coherent double filtration must still prove
the coefficientwise hypothesis; it is not a premise of the final target.
-/

open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem coefficient_bound_pole (k : ℕ) [NeZero k] (b : ℕ) (a M : ℝ)
    (H : ∀ m : ℕ, -a*((m : ℝ)/(b+1)+2*M)*((fullJetVectorBundle X C f k m).rank : ℝ) ≤
      (VectorBundle.degree (fullJetVectorBundle X C f k m) : ℝ))
    {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    -(a/(b+1))*(fullJetDimension X+1)*rankPole k z - 2*a*M ≤
      -(VectorBundle.degree (fullConeVectorBundle X C f) : ℝ)*degreePole k z := by
  let U := rankSeriesValue (Weights.jet k) (fullJetDimension X+1) z
  have hl := ((fullJet_weighted_rank_series X C f k hz.le hz1).mul_left (-(a/(b+1)))).sub
    ((fullJet_rank_series X C f k hz.le hz1).mul_left (2*a*M))
  have hr := fullJet_degree_series X C f k hz.le hz1
  have hs := hasSum_le (fun m => by
    have ht := mul_le_mul_of_nonneg_right (H m) (pow_nonneg hz.le m)
    convert! ht using 1 <;> ring) hl hr
  have he : U * (-(a/(b+1))*(fullJetDimension X+1)*rankPole k z - 2*a*M) ≤
      U * (-(VectorBundle.degree (fullConeVectorBundle X C f) : ℝ)*degreePole k z) := by
    convert! hs using 1 <;> dsimp [U] <;> ring
  exact (mul_le_mul_iff_right₀
    (rankSeriesValue_pos (Weights.jet k) (fullJetDimension X+1) hz.le hz1)).mp he

/-- The analytic part of the contradiction for the actual weight bundles.
The geometric derivation of H, including torsion, remains a separate task. -/
theorem no_filtration_bound (δ b : ℕ) [NeZero (δ*b)] (a M : ℝ) (ha : 0 < a)
    (hδ : 0 < δ)
    (hlarge : a*(fullJetDimension X+1)*δ <
      (VectorBundle.degree (fullConeVectorBundle X C f) : ℝ)*(harmonic (δ*b) : ℝ))
    (H : ∀ m : ℕ, -a*((m : ℝ)/(b+1)+2*M)*
      ((fullJetVectorBundle X C f (δ*b) m).rank : ℝ) ≤
      (VectorBundle.degree (fullJetVectorBundle X C f (δ*b) m) : ℝ)) : False := by
  apply harmonic_contradiction (fullJetDimension X+1) δ b a
    (VectorBundle.degree (fullConeVectorBundle X C f)) M ha (Nat.succ_pos _) hδ
  · simpa only [Nat.cast_add,Nat.cast_one] using hlarge
  · intro z hz hz1
    simpa only [Nat.cast_add,Nat.cast_one] using coefficient_bound_pole X C f (δ*b) b a M H hz hz1

end
end RationalCurves.JetAlgebra
