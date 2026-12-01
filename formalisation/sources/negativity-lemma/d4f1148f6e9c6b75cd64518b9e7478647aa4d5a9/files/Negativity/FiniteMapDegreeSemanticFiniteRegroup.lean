import Negativity.FiniteMapDegreeSemanticAssociatedFiber

/-! A finite-support regrouping lemma for the global degree calculation. -/

noncomputable section

namespace Negativity


theorem finsum_eq_sum_fibers_of_finite_support
    {α β : Type*} [DecidableEq β] (f : α → β) (w : α → ℚ)
    (hw : (Function.support w).Finite) :
    (∑ᶠ x, w x) =
      ∑ y ∈ hw.toFinset.image f,
        ∑ x ∈ hw.toFinset.filter (fun x => f x = y), w x := by
  classical
  rw [finsum_eq_finsetSum_of_support_subset w (s := hw.toFinset) (by
    intro x hx
    exact hw.mem_toFinset.mpr hx)]
  exact (Finset.sum_fiberwise_of_maps_to
    (fun x hx => Finset.mem_image_of_mem f hx) w).symm

end Negativity
