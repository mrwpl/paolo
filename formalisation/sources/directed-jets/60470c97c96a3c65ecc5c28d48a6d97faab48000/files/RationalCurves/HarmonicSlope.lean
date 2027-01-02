import RationalCurves.WeightedMonomialLimit
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# The numerical input to the Serre contradiction

Version 13, lines 176–178, 415–424 and 435. This file gives the
choice of jet order and rational twist, and the eventual strict sign.
The geometric degree bounds and global generation must be supplied
by the closure and Serre arguments, respectively.
-/

open Filter Topology
namespace RationalCurves.Weights

theorem jet_sum (k : ℕ) [NeZero k] :
    (jet k).reciprocalSum = (harmonic k : ℝ) := by
  unfold reciprocalSum harmonic
  rw [← Fin.sum_univ_eq_sum_range]
  simp [jet, one_div]

theorem harmonic_unbounded (δ : ℕ) (hδ : 0 < δ) :
    Tendsto (fun b : ℕ => (harmonic (δ*b) : ℝ)) atTop atTop := by
  have ht : Tendsto (fun b : ℕ => δ*b) atTop atTop :=
    tendsto_atTop_mono (fun b => Nat.le_mul_of_pos_left b hδ) tendsto_id
  simpa [Function.comp_def, harmonic, one_div] using
    Real.tendsto_sum_range_one_div_nat_succ_atTop.comp ht

/-- A rational choice: no rounding of a line-bundle exponent is used. -/
theorem choose_twist (r δ : ℕ) (hr : 0 < r) (hδ : 0 < δ)
    (a d : ℚ) (hd : 0 < d) :
    ∃ b : ℕ, 0 < b ∧ r * (δ : ℚ) * a < d * harmonic (δ*b) ∧
      ∃ t : ℚ, a / b < t ∧ t < d * harmonic (δ*b) / (r * ((δ*b : ℕ) : ℚ)) := by
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((harmonic_unbounded δ hδ).eventually
      (eventually_gt_atTop (((r * (δ : ℚ) * a / d : ℚ) : ℝ))))).exists
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  have h' : r * (δ : ℚ) * a / d < harmonic (δ*b) := by exact_mod_cast h
  have hh : r * (δ : ℚ) * a < d * harmonic (δ*b) := by
    rw [mul_comm d]
    exact (div_lt_iff₀ hd).mp h'
  refine ⟨b,hb,hh,exists_between ?_⟩
  rw [Nat.cast_mul, ← mul_assoc, div_mul_eq_div_div]
  apply (div_lt_div_iff_of_pos_right hb').mpr
  apply (lt_div_iff₀ (by positivity : 0 < (r : ℚ) * δ)).mpr
  rwa [mul_comm a]

variable (k r : ℕ) [NeZero k] [NeZero r]

theorem scaled_limit (d : ℚ) :
    Tendsto (fun m : ℕ => (d : ℝ) * (jet k).exponent r m /
        (m * ((jet k).count r m : ℝ))) atTop
      (𝓝 (((d * harmonic k / (r * (k : ℚ))) : ℚ) : ℝ)) := by
  have h := ((jet k).exponent_limit r).const_mul (d : ℝ)
  rw [jet_sum] at h
  have e : ((d * harmonic k / (r * (k : ℚ)) : ℚ) : ℝ) =
      (d : ℝ) * (1 / (r * (k : ℝ)) * (harmonic k : ℝ)) := by
    push_cast
    ring
  rw [e]
  simpa only [mul_div_assoc] using h

/-- The sign is eventually strict for *all* m, so it also holds on every
sufficiently divisible tail needed to make the rational twist integral. -/
theorem eventual_slope (d t : ℚ) (ht : t < d * harmonic k / (r * (k : ℚ))) :
    ∀ᶠ m : ℕ in atTop,
      m * t * (jet k).count r m < d * (jet k).exponent r m := by
  have ht' : (t : ℝ) < ((d * harmonic k / (r * (k : ℚ)) : ℚ) : ℝ) := by exact_mod_cast ht
  filter_upwards [(scaled_limit k r d).eventually (lt_mem_nhds ht'), eventually_gt_atTop 0]
    with m h hm
  have hp : 0 < (m : ℝ) * (jet k).count r m :=
    mul_pos (by exact_mod_cast hm) ((jet k).real_count_pos r m)
  have hh : (t : ℝ) * (m * ((jet k).count r m : ℝ)) <
      (d : ℝ) * (jet k).exponent r m := (lt_div_iff₀ hp).mp h
  rw [← mul_assoc, mul_comm (t : ℝ)] at hh
  exact_mod_cast hh

/-- Numerical incompatibility in line 435. The degree parameter is arbitrary. -/
theorem determinant_obstruction (d t : ℚ) (ht : t < d * harmonic k / (r * (k : ℚ))) :
    ∀ᶠ m : ℕ in atTop, ∀ D : ℚ,
      D ≤ -(d * (jet k).exponent r m) → D + m * t * (jet k).count r m < 0 := by
  filter_upwards [eventual_slope k r d t ht] with m h
  intro D hD
  linarith only [h, hD]

/-- A common multiple can simultaneously clear the twist, all block
denominators and any additional prescribed positive Serre modulus. -/
theorem divisible_obstruction (d t : ℚ) (ht : t < d * harmonic k / (r * (k : ℚ)))
    (N s : ℕ) (hs : 0 < s) :
    ∃ m : ℕ, N < m ∧ s ∣ m ∧ k.factorial ∣ m ∧
      ∃ z : ℤ, m * t = (z : ℚ) ∧ ∀ D : ℚ,
        D ≤ -(d * (jet k).exponent r m) → D + z * (jet k).count r m < 0 := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (determinant_obstruction k r d t ht)
  let u := (M + N + 1) * s * k.factorial
  let m := u * t.den
  have hu : M + N + 1 ≤ u := (Nat.le_mul_of_pos_right _ hs).trans
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have hm : M + N + 1 ≤ m := hu.trans (Nat.le_mul_of_pos_right _ t.den_pos)
  have hz : (m : ℚ) * t = ((u * t.num : ℤ) : ℚ) := by
    have hden : (t.den : ℚ) * t = t.num := by
      rw [mul_comm]
      exact ((div_eq_iff (by exact_mod_cast t.den_ne_zero : (t.den : ℚ) ≠ 0)).mp t.num_div_den).symm
    simp only [m, Nat.cast_mul, mul_assoc, hden, Int.cast_mul, Int.cast_natCast]
  refine ⟨m, by omega, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _, u * t.num, hz, ?_⟩
  rw [← hz]
  exact hM m (by omega)

end RationalCurves.Weights
