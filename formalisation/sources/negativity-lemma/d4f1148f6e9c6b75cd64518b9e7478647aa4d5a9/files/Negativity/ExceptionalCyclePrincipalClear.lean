import Negativity.ExceptionalCyclePrincipalCoefficients

/-! The exact rational-ratio inequality becomes coefficientwise effectivity
of an honest denominator-cleared Cartier principal twist. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem nsmul_addPrincipal_pow_effective_on_open_of_ratio
    {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (D : QWeilDivisor Y) (n b a : ℕ)
    (hnb : 0 < b * n)
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens)
    (hratio : ∀ z : Y, z ∈ V →
      0 ≤ ((D : AlgebraicCycle Y ℚ) z) +
        ((a : ℚ) / ((b * n : ℕ) : ℚ)) * (Y.ord h z : ℚ)) :
    ∀ z : Y, z ∈ V →
      0 ≤ ((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) :
        QWeilDivisor Y) : AlgebraicCycle Y ℚ) z) := by
  intro z hz
  rw [nsmul_addPrincipal_pow_coefficient D n b a h hh z]
  have hden : 0 < ((b * n : ℕ) : ℚ) := by exact_mod_cast hnb
  have heq : ((b * n : ℕ) : ℚ) * ((D : AlgebraicCycle Y ℚ) z) +
      (a : ℚ) * (Y.ord h z : ℚ) =
      ((b * n : ℕ) : ℚ) *
        (((D : AlgebraicCycle Y ℚ) z) +
          ((a : ℚ) / ((b * n : ℕ) : ℚ)) * (Y.ord h z : ℚ)) := by
    field_simp
  rw [heq]
  exact mul_nonneg hden.le (hratio z hz)

/-- Any positive rational shift can be represented at a prescribed positive
Cartier index after enlarging that index. -/
theorem exists_nat_ratio_at_cartier_index
    (q : ℚ) (hq : 0 < q) (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, 0 < b ∧
      q = (a : ℚ) / ((b * n : ℕ) : ℚ) := by
  let a : ℕ := q.num.natAbs * n
  let b : ℕ := q.den
  have hnum : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    have hnumI : (q.num.natAbs : ℤ) = q.num :=
      Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) hnumI
  refine ⟨a, b, q.pos, ?_⟩
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    _ = (a : ℚ) / ((b * n : ℕ) : ℚ) := by
      dsimp [a, b]
      simp only [Nat.cast_mul, hnum]
      field_simp

end Negativity
