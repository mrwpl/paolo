import Negativity.CurveNormalization
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
The standard weighted zero-cycle degree of a Weil divisor on a proper
integral curve. To use this for a line bundle, one still needs a rational
section, its divisor, and the theorem that every principal divisor on a
proper integral curve has degree zero.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Degree of a rational Weil divisor on a proper curve over a field.
The sum weights each codimension-one point by its residue-field degree.
This is Mathlib's genuine algebraic-cycle degree, not a placeholder for
line-bundle degree. -/
def curveWeilDegree {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} (sC : C ⟶ Spec K) [IsProper sC]
    (D : QWeilDivisor C) : ℚ := by
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
  exact AlgebraicCycle.degree sC (D : AlgebraicCycle C ℚ)

/-- The weighted degree of the zero divisor is zero. -/
theorem curveWeilDegree_zero {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} (sC : C ⟶ Spec K) [IsProper sC] :
    curveWeilDegree sC (0 : QWeilDivisor C) = 0 := by
  unfold curveWeilDegree
  simp

/-- Weighted degree is additive on Weil divisors. -/
theorem curveWeilDegree_add {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} (sC : C ⟶ Spec K) [IsProper sC]
    (D E : QWeilDivisor C) :
    curveWeilDegree sC (D + E) =
      curveWeilDegree sC D + curveWeilDegree sC E := by
  unfold curveWeilDegree
  simp

theorem curveWeilDegree_neg {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} (sC : C ⟶ Spec K) [IsProper sC]
    (D : QWeilDivisor C) :
    curveWeilDegree sC (-D) = -curveWeilDegree sC D := by
  have h := curveWeilDegree_add sC D (-D)
  rw [add_neg_cancel, curveWeilDegree_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Degree scales by a positive integral Cartier multiple at the Weil-cycle
level. This is one arithmetic ingredient for a rational intersection degree;
the line-bundle tensor-power and choice-independence bridges remain open. -/
theorem curveWeilDegree_nsmul {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} (sC : C ⟶ Spec K) [IsProper sC]
    (n : ℕ) (D : QWeilDivisor C) :
    curveWeilDegree sC (n • D) = n • curveWeilDegree sC D := by
  unfold curveWeilDegree
  simp

/-- Dividing the degree of any positive integral multiple recovers the
original rational Weil degree. This verifies denominator independence once
a divisor on the normalized curve has actually been constructed. -/
theorem curveWeilDegree_div_multiple {K : CommRingCat.{u}} [Field K]
    {C : Scheme.{u}} (sC : C ⟶ Spec K) [IsProper sC]
    (n : ℕ) (hn : 0 < n) (D : QWeilDivisor C) :
    curveWeilDegree sC (n • D) / (n : ℚ) = curveWeilDegree sC D := by
  rw [curveWeilDegree_nsmul, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.ne_of_gt hn)

end Negativity
