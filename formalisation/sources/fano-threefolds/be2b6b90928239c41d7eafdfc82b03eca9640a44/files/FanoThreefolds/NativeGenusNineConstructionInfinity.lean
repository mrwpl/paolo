import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice

/-- When x=0 in the slice Aᵢᵢ=y, Bᵢᵢ=−x, the dual adjugate identities and
the determinant of B eliminate the opposite chart over every residue field
of characteristic zero. Here a,b,c are the off-diagonals of B. -/
theorem infinity_dual {K : Type u} [Field K] [CharZero K] (y a b c : K)
    (ha : -(a ^ 2) = y ^ 2) (hb : -(b ^ 2) = y ^ 2) (hc : -(c ^ 2) = y ^ 2)
    (hdet : 2 * a * b * c = 0) : y = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hprod : a = 0 ∨ b = 0 ∨ c = 0 := by
    simpa [mul_eq_zero, or_assoc] using hdet
  have hy : y = 0 := by
    rcases hprod with rfl | rfl | rfl
    · simpa using ha.symm
    · simpa using hb.symm
    · simpa using hc.symm
  subst y
  simpa using And.intro ha (And.intro hb hc)

/-- The remaining symmetric matrix has zero diagonal and all of its
two-by-two principal minors vanish. Hence all its entries vanish at this point. -/
theorem infinity_primal {K : Type u} [Field K] (a b c : K)
    (ha : -(a ^ 2) = 0) (hb : -(b ^ 2) = 0) (hc : -(c ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  simpa using And.intro ha (And.intro hb hc)

end FanoThreefolds.PanelE.GenusNine.TestSlice
