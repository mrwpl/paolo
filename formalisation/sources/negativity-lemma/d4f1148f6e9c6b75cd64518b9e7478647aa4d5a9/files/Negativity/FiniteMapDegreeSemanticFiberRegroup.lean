import Negativity.FiniteMapDegreeSemanticTargetMaximal

noncomputable section

namespace Negativity

theorem sum_support_filter_eq_sum_fiber
    {α β : Type*} [DecidableEq β]
    (f : α → β) (w : α → ℚ)
    (hw : (Function.support w).Finite)
    (y : β) (hfin : (f ⁻¹' {y}).Finite) :
    letI : Fintype {x : α // f x = y} := hfin.fintype
    ∑ x ∈ hw.toFinset.filter (fun x => f x = y), w x =
      ∑ x : {x : α // f x = y}, w x.1 := by
  classical
  letI : Fintype {x : α // f x = y} := by
    have : (f ⁻¹' {y}).Finite := hfin
    exact this.fintype
  let s := hw.toFinset.filter (fun x => f x = y)
  let t := hfin.toFinset
  have hsub : s ⊆ t := by
    intro x hx
    exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hzero : ∀ x ∈ t, x ∉ s → w x = 0 := by
    intro x hxt hxs
    have hxnot : x ∉ hw.toFinset := by
      intro hxs'
      exact hxs (Finset.mem_filter.mpr ⟨hxs', hfin.mem_toFinset.mp hxt⟩)
    by_contra hn
    exact hxnot (hw.mem_toFinset.mpr hn)
  calc
    ∑ x ∈ s, w x = ∑ x ∈ t, w x := Finset.sum_subset hsub hzero
    _ = ∑ x : {x : α // f x = y}, w x.1 :=
      Finset.sum_subtype t (fun x => hfin.mem_toFinset) w

end Negativity
