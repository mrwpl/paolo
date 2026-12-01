import Negativity.NegativityReductionPrincipalPower
import Negativity.ExceptionalCycleRatio

/-! Coefficients of a denominator-cleared principal adjustment.  The
adjusted divisor uses an honest Cartier presentation, while the ratio
selection is carried out only on finite Weil coefficients. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem nsmul_addPrincipal_pow_coefficient
    {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (D : QWeilDivisor Y) (n b a : ℕ)
    (h : Y.functionField) (hh : h ≠ 0) (y : Y) :
    ((((b • (n • D)) + principalQWeilDivisor Y (h ^ a) : QWeilDivisor Y) :
      AlgebraicCycle Y ℚ) y) =
      ((b * n : ℕ) : ℚ) * ((D : AlgebraicCycle Y ℚ) y) +
        (a : ℚ) * (Y.ord h y : ℚ) := by
  change b • (n • ((D : AlgebraicCycle Y ℚ) y)) +
    (Y.ord (h ^ a) y : ℚ) = _
  rw [schemeOrd_pow Y h hh a y]
  simp [nsmul_eq_mul]
  ring

end Negativity
