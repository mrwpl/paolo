import Negativity.ExceptionalCycleFiniteProduct

/-! An indexed finite family of nonzero ideals in a domain has a common
nonzero member. -/

noncomputable section

namespace Negativity

theorem exists_nonzero_mem_all_finite_ideal_family
    {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (I : ι → Ideal R)
    (hs : ∀ i ∈ s, I i ≠ ⊥) :
    ∃ g : R, g ≠ 0 ∧ ∀ i ∈ s, g ∈ I i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i s his ih =>
    obtain ⟨g, hg0, hg⟩ := ih (by
      intro j hj
      exact hs j (Finset.mem_insert_of_mem hj))
    obtain ⟨a, haI, ha0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hs i (Finset.mem_insert_self i s))
    refine ⟨g * a, mul_ne_zero hg0 ha0, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simpa only [mul_comm] using (Ideal.mul_mem_right g (I j) haI)
    · exact Ideal.mul_mem_right a (I j) (hg j hjs)

end Negativity
