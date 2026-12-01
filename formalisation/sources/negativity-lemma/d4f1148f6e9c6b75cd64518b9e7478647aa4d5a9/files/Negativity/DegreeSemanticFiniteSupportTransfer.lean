import Mathlib.Algebra.BigOperators.Finprod

/-! Finite support transfers from a rational weight through an injective
point map when a natural weight is its pointwise cast. -/

namespace Negativity

theorem finiteSupport_nat_of_cast_comp_eq
    {α β : Type*} (i : α → β) (hi : Function.Injective i)
    (v : β → ℚ) (w : α → ℕ)
    (hvw : ∀ a, (w a : ℚ) = v (i a))
    (hv : v.support.Finite) : w.support.Finite := by
  have hsubset : w.support ⊆ i ⁻¹' v.support := by
    intro a ha
    change v (i a) ≠ 0
    rw [← hvw]
    exact_mod_cast ha
  exact (hv.preimage hi.injOn).subset hsubset

end Negativity
