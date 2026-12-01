import Negativity.FiniteMapDegreeSemanticFiberRegroup

/-! Global finite-support scaling follows from a scalar identity on every
finite fiber. The common indexing set includes both supports, so no
surjectivity or nonzero-scalar assumption is needed. -/

noncomputable section

namespace Negativity

theorem finsum_scalar_of_finite_fiber_scalar
    {α β : Type*} [DecidableEq β]
    (f : α → β) (w : α → ℚ) (v : β → ℚ) (a : ℚ)
    (hw : (Function.support w).Finite)
    (hv : (Function.support v).Finite)
    (hfin : ∀ y : β, (f ⁻¹' {y}).Finite)
    (hfib : ∀ y : β,
      letI : Fintype {x : α // f x = y} := (hfin y).fintype
      ∑ x : {x : α // f x = y}, w x.1 = a * v y) :
    (∑ᶠ x, w x) = a * (∑ᶠ y, v y) := by
  classical
  let s := hw.toFinset
  let t := s.image f ∪ hv.toFinset
  have hwt : ∀ x ∈ s, f x ∈ t := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem f hx)
  have hvs : Function.support v ⊆ (t : Set β) := by
    intro y hy
    exact Finset.mem_union_right _ (hv.mem_toFinset.mpr hy)
  let fiberSum : β → ℚ := fun y =>
    letI : Fintype {x : α // f x = y} := (hfin y).fintype
    ∑ x : {x : α // f x = y}, w x.1
  calc
    (∑ᶠ x, w x) = ∑ x ∈ s, w x :=
      finsum_eq_finsetSum_of_support_subset w (by
        intro x hx
        exact hw.mem_toFinset.mpr hx)
    _ = ∑ y ∈ t, ∑ x ∈ s.filter (fun x => f x = y), w x :=
      (Finset.sum_fiberwise_of_maps_to hwt w).symm
    _ = ∑ y ∈ t, fiberSum y := by
      apply Finset.sum_congr rfl
      intro y _
      exact sum_support_filter_eq_sum_fiber f w hw y (hfin y)
    _ = ∑ y ∈ t, a * v y := by
      apply Finset.sum_congr rfl
      intro y _
      exact hfib y
    _ = a * ∑ y ∈ t, v y := by rw [Finset.mul_sum]
    _ = a * (∑ᶠ y, v y) := by
      rw [finsum_eq_finsetSum_of_support_subset v hvs]

end Negativity
