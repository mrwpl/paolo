import Negativity.PrincipalOrderFiberSum

/-! Arithmetic split of a finitely supported integer order function into
its positive and negative weighted sums. -/

noncomputable section

namespace Negativity

universe u

theorem weightedFinsum_eq_positive_sub_negative
    {α : Type u} (a : α → ℤ) (w : α → ℕ)
    (hsupp : {x : α | a x ≠ 0}.Finite)
    [Fintype {x : α // 0 < a x}]
    [Fintype {x : α // a x < 0}] :
    (∑ᶠ x : α, (w x : ℚ) * (a x : ℚ)) =
      (∑ x : {x : α // 0 < a x}, (((a x.1).toNat * w x.1 : ℕ) : ℚ)) -
      (∑ x : {x : α // a x < 0}, (((-a x.1).toNat * w x.1 : ℕ) : ℚ)) := by
  classical
  let S : Finset α := hsupp.toFinset
  let F : α → ℚ := fun x => (w x : ℚ) * (a x : ℚ)
  have hsupport : Function.support F ⊆ (S : Set α) := by
    intro x hx
    by_contra hxS
    have hz : a x = 0 := by
      by_contra hne
      exact hxS (hsupp.mem_toFinset.mpr hne)
    exact hx (by simp [F, hz])
  have hposIndex : Finset.subtype (fun x => 0 < a x) S = Finset.univ := by
    ext x
    simp only [Finset.mem_subtype, Finset.mem_univ, iff_true]
    exact hsupp.mem_toFinset.mpr (ne_of_gt x.2)
  have hnegIndex : Finset.subtype (fun x => a x < 0) S = Finset.univ := by
    ext x
    simp only [Finset.mem_subtype, Finset.mem_univ, iff_true]
    exact hsupp.mem_toFinset.mpr (ne_of_lt x.2)
  have hpos : (∑ x ∈ S with 0 < a x, F x) =
      ∑ x : {x : α // 0 < a x}, (((a x.1).toNat * w x.1 : ℕ) : ℚ) := by
    rw [← Finset.sum_subtype_eq_sum_filter, hposIndex]
    apply Finset.sum_congr rfl
    intro x hx
    dsimp [F]
    have hcast : ((a x.1).toNat : ℤ) = a x.1 := Int.toNat_of_nonneg x.2.le
    have hcastQ : (((a x.1).toNat : ℕ) : ℚ) = (a x.1 : ℚ) := by
      exact_mod_cast hcast
    rw [Nat.cast_mul, hcastQ]
    ring
  have hnegFilter : S.filter (fun x => ¬ 0 < a x) =
      S.filter (fun x => a x < 0) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hnot⟩
      have hne : a x ≠ 0 := hsupp.mem_toFinset.mp hxS
      exact ⟨hxS, by omega⟩
    · rintro ⟨hxS, hlt⟩
      exact ⟨hxS, by omega⟩
  have hneg : (∑ x ∈ S with ¬ 0 < a x, F x) =
      -(∑ x : {x : α // a x < 0}, (((-a x.1).toNat * w x.1 : ℕ) : ℚ)) := by
    rw [hnegFilter, ← Finset.sum_subtype_eq_sum_filter, hnegIndex,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    dsimp [F]
    have hcast : ((-a x.1).toNat : ℤ) = -a x.1 :=
      Int.toNat_of_nonneg (by omega)
    have hcastQ : (((-a x.1).toNat : ℕ) : ℚ) = -(a x.1 : ℚ) := by
      exact_mod_cast hcast
    rw [Nat.cast_mul, hcastQ]
    ring
  rw [finsum_eq_finsetSum_of_support_subset F hsupport]
  change (∑ x ∈ S, F x) = _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => 0 < a x) F,
    hpos, hneg]
  ring

end Negativity

