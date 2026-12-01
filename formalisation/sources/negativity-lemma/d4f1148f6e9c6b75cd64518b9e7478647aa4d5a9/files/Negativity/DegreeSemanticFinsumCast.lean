import Mathlib.Algebra.BigOperators.Finprod

/-! Casting a finitely supported natural weighted degree to rational coefficients. -/

namespace Negativity

theorem natCast_finsum_of_finiteSupport
    {α : Type*} (w : α → ℕ) (hw : w.support.Finite) :
    ((∑ᶠ x, w x : ℕ) : ℚ) = ∑ᶠ x, (w x : ℚ) :=
  (Nat.castAddMonoidHom ℚ).map_finsum hw

end Negativity
