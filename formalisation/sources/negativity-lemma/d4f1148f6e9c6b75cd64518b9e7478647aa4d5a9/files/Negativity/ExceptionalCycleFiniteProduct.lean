import Negativity.NegativityReductionAffineCenter

/-! A finite set of nonzero ideals in a domain has a common nonzero element.
This is used only to choose one regular function vanishing at finitely many
exceptional centers. -/

noncomputable section

namespace Negativity

theorem exists_nonzero_mem_all_finite_nonzero_ideals
    {R : Type*} [CommRing R] [IsDomain R]
    (s : Finset (Ideal R)) (hs : ∀ I ∈ s, I ≠ ⊥) :
    ∃ g : R, g ≠ 0 ∧ ∀ I ∈ s, g ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert I s hIs ih =>
    obtain ⟨g, hg0, hg⟩ := ih (by
      intro J hJ
      exact hs J (Finset.mem_insert_of_mem hJ))
    obtain ⟨a, haI, ha0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hs I (Finset.mem_insert_self I s))
    refine ⟨g * a, mul_ne_zero hg0 ha0, ?_⟩
    intro J hJ
    rcases Finset.mem_insert.mp hJ with rfl | hJs
    · simpa only [mul_comm] using (Ideal.mul_mem_right g J haI)
    · exact Ideal.mul_mem_right a J (hg J hJs)

end Negativity
