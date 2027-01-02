import RationalCurves.JetAlgebra.ActualDoubleFactorDegree
import RationalCurves.JetAlgebra.GlobalJetNumerics

/-! Sum the actual coherent double-factor degree bounds, conditional on
an actual generic rank-zero tail. The geometric derivation of the tail
is a separate obligation, not an assumption of the final theorem. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem actual_factor_uniform_bound_of_rank_tail (k b M m : ℕ) (hbk : b ≤ k)
    (ha : 0 ≤ (LineBundle.ofModules (fullCurveLine X C f)).degree)
    (htail : ∀ p i : ℕ, M ≤ i → coherentRank (fullCoherentDoubleFactor X C f k b p i m) = 0)
    (p i : ℕ) :
    -( (LineBundle.ofModules (fullCurveLine X C f)).degree : ℝ) *
      ((m : ℝ)/((b : ℝ)+1)+2*(M : ℝ)) *
        (coherentRank (fullCoherentDoubleFactor X C f k b p i m) : ℝ) ≤
      (coherentDegree C (fullCoherentDoubleFactor X C f k b p i m) : ℝ) := by
  let a : ℝ := (LineBundle.ofModules (fullCurveLine X C f)).degree
  have haR : 0 ≤ a := by
    dsimp only [a]
    exact_mod_cast ha
  have hb : -a * ((p : ℝ)+2*(i : ℝ)) *
      (coherentRank (fullCoherentDoubleFactor X C f k b p i m) : ℝ) ≤
      (coherentDegree C (fullCoherentDoubleFactor X C f k b p i m) : ℝ) := by
    dsimp only [a]
    exact_mod_cast fullCoherentDoubleFactor_degree_lower_bound X C f k b p i m hbk
  by_cases hi : M ≤ i
  · simpa only [htail p i hi,Nat.cast_zero,mul_zero] using hb
  by_cases hcut : m < p*(b+1)+i
  · have hz := coherentRank_zero_of_isZero _ (fullCoherentDoubleFactor_cutoff X C f k b p i m hcut)
    simpa only [hz,Nat.cast_zero,mul_zero] using hb
  have hpNat : p*(b+1) ≤ m := by omega
  have hpMul : (p : ℝ)*((b : ℝ)+1) ≤ (m : ℝ) := by exact_mod_cast hpNat
  have hp : (p : ℝ) ≤ (m : ℝ)/((b : ℝ)+1) :=
    (le_div_iff₀ (by positivity : 0 < (b : ℝ)+1)).mpr hpMul
  have hiR : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hi))
  have hcoef : (p : ℝ)+2*(i : ℝ) ≤ (m : ℝ)/((b : ℝ)+1)+2*(M : ℝ) := by linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hcoef (neg_nonpos.mpr haR))
    (Nat.cast_nonneg _)).trans hb

theorem fullJet_coefficient_bound_of_rank_tail (k b M m : ℕ) (hbk : b ≤ k)
    (ha : 0 ≤ (LineBundle.ofModules (fullCurveLine X C f)).degree)
    (htail : ∀ p i : ℕ, M ≤ i → coherentRank (fullCoherentDoubleFactor X C f k b p i m) = 0) :
    -((LineBundle.ofModules (fullCurveLine X C f)).degree : ℝ) *
      ((m : ℝ)/((b : ℝ)+1)+2*(M : ℝ)) *
        (coherentRank ((fullJetAlgebra X C f k).part m) : ℝ) ≤
      (coherentDegree C ((fullJetAlgebra X C f k).part m) : ℝ) := by
  let c : ℝ := -((LineBundle.ofModules (fullCurveLine X C f)).degree : ℝ) *
    ((m : ℝ)/((b : ℝ)+1)+2*(M : ℝ))
  have hr : (coherentRank ((fullJetAlgebra X C f k).part m) : ℝ) =
      ∑ p ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1),
        (coherentRank (fullCoherentDoubleFactor X C f k b p i m) : ℝ) := by
    exact_mod_cast fullJet_double_rank_sum X C f k b m
  have hd : (coherentDegree C ((fullJetAlgebra X C f k).part m) : ℝ) =
      ∑ p ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1),
        (coherentDegree C (fullCoherentDoubleFactor X C f k b p i m) : ℝ) := by
    exact_mod_cast fullJet_double_degree_sum X C f k b m
  calc
    _ = c * (∑ p ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1),
        (coherentRank (fullCoherentDoubleFactor X C f k b p i m) : ℝ)) := congrArg (fun r => c*r) hr
    _ = ∑ p ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1),
        c * (coherentRank (fullCoherentDoubleFactor X C f k b p i m) : ℝ) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ p ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1),
        (coherentDegree C (fullCoherentDoubleFactor X C f k b p i m) : ℝ) :=
      Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun i hi =>
        actual_factor_uniform_bound_of_rank_tail X C f k b M m hbk ha htail p i))
    _ = _ := hd.symm

theorem fullVector_coefficient_bound_of_rank_tail [CharZero K]
    (k : ℕ) [NeZero k] (b M m : ℕ) (hbk : b ≤ k)
    (ha : 0 ≤ (LineBundle.ofModules (fullCurveLine X C f)).degree)
    (htail : ∀ p i : ℕ, M ≤ i → coherentRank (fullCoherentDoubleFactor X C f k b p i m) = 0) :
    -((LineBundle.ofModules (fullCurveLine X C f)).degree : ℝ) *
      ((m : ℝ)/((b : ℝ)+1)+2*(M : ℝ)) * ((fullJetVectorBundle X C f k m).rank : ℝ) ≤
      (VectorBundle.degree (fullJetVectorBundle X C f k m) : ℝ) := by
  have h := fullJet_coefficient_bound_of_rank_tail X C f k b M m hbk ha htail
  rw [globalJet_rank_eq_full C k m X f,globalJet_degree_eq_full C k m X f] at h
  exact h

end
end RationalCurves.JetAlgebra
