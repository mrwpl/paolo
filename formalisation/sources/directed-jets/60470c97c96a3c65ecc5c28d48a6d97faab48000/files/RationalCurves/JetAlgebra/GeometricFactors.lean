import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Harmonic.Defs

/-! The finite geometric factors in the manuscript's z → 1 limit.
This file proves no assertion about the geometric jet algebra yet. -/

open Filter Topology Finset

namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

def geometricFactor (q : ℕ) (z : ℝ) : ℝ := ∑ i ∈ range q, z ^ i

theorem geometricFactor_one (q : ℕ) : geometricFactor q 1 = (q : ℝ) := by
  simp [geometricFactor]

theorem geometricFactor_continuous (q : ℕ) : Continuous (geometricFactor q) := by
  unfold geometricFactor
  fun_prop

def normalizedFactor (q : ℕ) (z : ℝ) : ℝ := (1-z) * z^q / (1-z^q)

theorem normalizedFactor_eq (q : ℕ) (z : ℝ) (hz : z ≠ 1) :
    normalizedFactor q z = z^q / geometricFactor q z := by
  have h : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold normalizedFactor geometricFactor
  rw [← geom_sum_mul_neg z q, mul_comm (∑ i ∈ range q, z^i) (1-z)]
  exact mul_div_mul_left _ _ h

theorem normalizedFactor_limit (q : ℕ) (hq : 0 < q) :
    Tendsto (normalizedFactor q) (𝓝[<] 1) (𝓝 (1/(q : ℝ))) := by
  have hnum : Tendsto (fun z : ℝ => z^q) (𝓝 1) (𝓝 (1^q)) :=
    (continuous_id.pow q).continuousAt.tendsto
  have hden : Tendsto (geometricFactor q) (𝓝 1) (𝓝 (q : ℝ)) := by
    simpa only [geometricFactor_one] using (geometricFactor_continuous q).continuousAt.tendsto (x := 1)
  have hlim : Tendsto (fun z : ℝ => z^q / geometricFactor q z) (𝓝[<] 1)
      (𝓝 (1/(q : ℝ))) := by
    have h := (hnum.div hden (by exact_mod_cast hq.ne')).mono_left
      (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    convert! h using 1
    simp
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (normalizedFactor_eq q z (ne_of_lt hz)).symm

end
end RationalCurves.JetAlgebra
