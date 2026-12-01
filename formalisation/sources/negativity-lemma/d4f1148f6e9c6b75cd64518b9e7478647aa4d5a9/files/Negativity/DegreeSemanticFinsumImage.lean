import Mathlib.Algebra.BigOperators.Finprod

/-!
Reindexing a finitely supported weighted degree along an injective closed
subscheme map when all nonzero terms lie in its image.
-/

namespace Negativity

theorem finsum_eq_finsum_comp_of_support_subset_range
    {α β : Type*} (i : α → β) (hi : Function.Injective i)
    (w : β → ℚ) (hw : Function.support w ⊆ Set.range i) :
    (∑ᶠ b, w b) = ∑ᶠ a, w (i a) := by
  calc
    (∑ᶠ b, w b) = ∑ᶠ b ∈ Set.range i, w b := by
      rw [← finsum_mem_univ]
      apply finsum_mem_inter_support_eq' w
      intro b hb
      exact ⟨fun _ => hw hb, fun _ => trivial⟩
    _ = ∑ᶠ a, w (i a) := finsum_mem_range hi

end Negativity
