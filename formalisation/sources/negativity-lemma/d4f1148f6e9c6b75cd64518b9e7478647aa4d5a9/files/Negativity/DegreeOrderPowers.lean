import Negativity.PrincipalSupport

/-! Elementary order-scaling laws needed for positive Cartier multiples. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

theorem schemeOrd_one
    (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (x : C) : C.ord (1 : C.functionField) x = 0 := by
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, Set.mem_univ _⟩⟩
  convert C.ord_of_isUnit (U := ⊤) (f := (1 : Γ(C, ⊤))) isUnit_one
    (Set.mem_univ x) using 1
  simp

/-- The actual order of a nonzero rational function scales under a natural
power, pointwise on any locally Noetherian integral scheme. -/
theorem schemeOrd_pow
    (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (h : C.functionField) (hh : h ≠ 0) (n : ℕ) (x : C) :
    C.ord (h ^ n) x = n • C.ord h x := by
  induction n with
  | zero => simp [schemeOrd_one]
  | succ n ih =>
    rw [pow_succ, C.ord_mul (pow_ne_zero n hh) hh, ih, succ_nsmul]

end Negativity
