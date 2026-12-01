import Negativity.TargetInterface

/-!
The finite-dimensional sign extraction used in Kollár–Mori 3.41.  The
geometric input is the strict negativity of the quadratic form on a
nonzero effective exceptional combination; this file does not assume or
prove that surface-geometric input.
-/

namespace Negativity

theorem negative_quadratic_form_has_negative_component
    {ι : Type*} [Fintype ι]
    (b : ι → ι → ℚ) (a : ι → ℚ)
    (ha : ∀ i, 0 ≤ a i)
    (hneg : (∑ i, a i * (∑ j, b i j * a j)) < 0) :
    ∃ i, 0 < a i ∧ (∑ j, b i j * a j) < 0 := by
  classical
  by_contra h
  have hterm (i : ι) : 0 ≤ a i * (∑ j, b i j * a j) := by
    by_cases hai : 0 < a i
    · have hrow : 0 ≤ ∑ j, b i j * a j := by
        exact le_of_not_gt (fun hlt => h ⟨i, hai, hlt⟩)
      exact mul_nonneg (ha i) hrow
    · have hazero : a i = 0 := le_antisymm (le_of_not_gt hai) (ha i)
      simp [hazero]
  exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => hterm i)) hneg

end Negativity
