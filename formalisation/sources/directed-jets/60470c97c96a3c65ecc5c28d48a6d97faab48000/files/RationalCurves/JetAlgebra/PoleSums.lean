import RationalCurves.JetAlgebra.GeometricFactors

/-! The two finite pole sums appearing in the manuscript.
The identities with the actual jet-algebra Hilbert series are separate targets. -/

open Filter Topology Finset
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

def degreePole (k : ℕ) (z : ℝ) : ℝ := ∑ q ∈ range k, z^(q+1)/(1-z^(q+1))

def rankPole (k : ℕ) (z : ℝ) : ℝ :=
  ∑ q ∈ range k, (q+1 : ℝ) * (z^(q+1)/(1-z^(q+1)))

theorem normalize_degreePole (k : ℕ) (z : ℝ) :
    (1-z) * degreePole k z = ∑ q ∈ range k, normalizedFactor (q+1) z := by
  simp only [degreePole, mul_sum, normalizedFactor, mul_div_assoc]

theorem normalize_rankPole (k : ℕ) (z : ℝ) :
    (1-z) * rankPole k z = ∑ q ∈ range k, (q+1 : ℝ) * normalizedFactor (q+1) z := by
  simp only [rankPole, mul_sum]
  apply sum_congr rfl
  intro q _
  unfold normalizedFactor
  ring

theorem degreePole_limit (k : ℕ) :
    Tendsto (fun z : ℝ => (1-z) * degreePole k z) (𝓝[<] 1) (𝓝 (harmonic k : ℝ)) := by
  have h := tendsto_finsetSum (range k) (fun q _ => normalizedFactor_limit (q+1) (by omega))
  have he : (∑ q ∈ range k, (1 : ℝ)/(q+1)) = (harmonic k : ℝ) := by
    simp [harmonic, one_div]
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [he] at h
  simpa only [normalize_degreePole] using h

theorem rankPole_limit (k : ℕ) :
    Tendsto (fun z : ℝ => (1-z) * rankPole k z) (𝓝[<] 1) (𝓝 (k : ℝ)) := by
  have h := tendsto_finsetSum (range k) (fun q _ =>
    (normalizedFactor_limit (q+1) (by omega)).const_mul (q+1 : ℝ))
  have he : (∑ q ∈ range k, (q+1 : ℝ) * (1/(q+1))) = (k : ℝ) := by
    calc
      _ = ∑ q ∈ range k, (1 : ℝ) := by
        apply sum_congr rfl
        intro q _
        exact mul_one_div_cancel (by positivity)
      _ = _ := by simp
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [he] at h
  simpa only [normalize_rankPole] using h

end
end RationalCurves.JetAlgebra
