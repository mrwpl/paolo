import RationalCurves.ScalarDegreeLimit
import RationalCurves.HarmonicSlope

/-! The sign on the factorial progression follows by taking this
particular subsequence in the scalar-matrix limit of version 13. -/

open Filter Topology
namespace RationalCurves.Weights

theorem scalar_strict_twist (k r : ℕ) [NeZero k] [NeZero r] (d : ℤ) (t : ℚ)
    (ht : t < d * harmonic k / (r * (k : ℚ))) (q z : ℕ)
    (hq : 0 < q) (hz : ((q * k.factorial : ℕ) : ℚ) * t = z) :
    ∀ᶠ w : ℕ in atTop, let m := w*q*k.factorial; ∀ D : ℤ, D ≤ -(d * ((jet k).exponent r m : ℤ)) →
        D + (w*z : ℕ) * ((jet k).count r m : ℤ) < 0 := by
  have hm : Tendsto (fun w : ℕ => w*q*k.factorial) atTop atTop :=
    tendsto_atTop_mono (fun w => (Nat.le_mul_of_pos_right w hq).trans
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))) tendsto_id
  have lim := (((jet k).scalar_limit r).const_mul (d : ℝ)).comp hm
  rw [jet_sum] at lim
  have hlt : (t : ℝ) < (d : ℝ) * (1 / (r * (k : ℝ)) * (harmonic k : ℝ)) := by
    rw [one_div, ← div_eq_inv_mul, ← mul_div_assoc]
    exact_mod_cast ht
  filter_upwards [lim.eventually (lt_mem_nhds hlt), hm.eventually (eventually_gt_atTop 0)]
    with w h hw
  intro m D hD
  have hp : 0 < (m : ℝ) * (jet k).count r m :=
    mul_pos (by exact_mod_cast hw) ((jet k).real_count_pos r m)
  change (t : ℝ) < (d : ℝ) * ((jet k).exponent r m / (m * ((jet k).count r m : ℝ))) at h
  rw [← mul_div_assoc, lt_div_iff₀ hp, ← mul_assoc, mul_comm (t : ℝ)] at h
  have e : (m : ℚ) * t = ((w*z : ℕ) : ℚ) := by
    rw [Nat.cast_mul w z,← hz,← mul_assoc,← Nat.cast_mul,← Nat.mul_assoc]
  have e' : (m : ℝ) * (t : ℝ) = ((w*z : ℕ) : ℝ) := by exact_mod_cast e
  rw [e'] at h
  have hs : (w*z : ℕ) * ((jet k).count r m : ℤ) < d * ((jet k).exponent r m : ℤ) := by
    exact_mod_cast h
  omega

end RationalCurves.Weights
