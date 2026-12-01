import Negativity.ExceptionalCycleMinimum
import Mathlib.Data.Set.Finite.Lemmas

/-! A finite-support coefficient lemma for a local principal adjustment.
If a nonnegative order function is strictly positive on every negative
component in an open set, a rational multiple clears all those negative
coefficients and vanishes on at least one component.  No Cartierness of
the positive or negative Weil parts is asserted. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exists_principal_ratio_boundary
    {Y : Scheme.{u}} [CompactSpace Y]
    (D : QWeilDivisor Y) (V : Y.Opens) (v : Y → ℚ)
    (hv : ∀ z : Y, z ∈ V → 0 ≤ v z)
    (hvpos : ∀ z : Y, z ∈ V →
      ((D : AlgebraicCycle Y ℚ) z) < 0 → 0 < v z)
    (hneg : ∃ z : Y, z ∈ V ∧
      ((D : AlgebraicCycle Y ℚ) z) < 0) :
    ∃ y : Y, y ∈ V ∧ ((D : AlgebraicCycle Y ℚ) y) < 0 ∧
      0 < (-((D : AlgebraicCycle Y ℚ) y)) / v y ∧
      ((D : AlgebraicCycle Y ℚ) y) +
        ((-((D : AlgebraicCycle Y ℚ) y)) / v y) * v y = 0 ∧
      ∀ z : Y, z ∈ V →
        0 ≤ ((D : AlgebraicCycle Y ℚ) z) +
          ((-((D : AlgebraicCycle Y ℚ) y)) / v y) * v z := by
  let S : Set Y := {z | z ∈ V ∧ ((D : AlgebraicCycle Y ℚ) z) < 0}
  have hfinite : S.Finite :=
    (negative_coefficient_support_finite D).subset (by
      intro z hz
      exact hz.2)
  have hnonempty : S.Nonempty := by
    obtain ⟨z, hzV, hzneg⟩ := hneg
    exact ⟨z, hzV, hzneg⟩
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S
    (fun z => (-((D : AlgebraicCycle Y ℚ) z)) / v z)
    hfinite hnonempty
  have hvy : 0 < v y := hvpos y hy.1 hy.2
  have hq : 0 < (-((D : AlgebraicCycle Y ℚ) y)) / v y :=
    div_pos (neg_pos.mpr hy.2) hvy
  refine ⟨y, hy.1, hy.2, hq, ?_, ?_⟩
  · field_simp
    ring
  · intro z hzV
    by_cases hzneg : ((D : AlgebraicCycle Y ℚ) z) < 0
    · have hvz : 0 < v z := hvpos z hzV hzneg
      have hratio := hmax z ⟨hzV, hzneg⟩
      have hbound : -((D : AlgebraicCycle Y ℚ) z) ≤
          ((-((D : AlgebraicCycle Y ℚ) y)) / v y) * v z :=
        (div_le_iff₀ hvz).mp hratio
      linarith
    · have hdz : 0 ≤ ((D : AlgebraicCycle Y ℚ) z) := le_of_not_gt hzneg
      have hvz : 0 ≤ v z := hv z hzV
      exact add_nonneg hdz (mul_nonneg (le_of_lt hq) hvz)

end Negativity
