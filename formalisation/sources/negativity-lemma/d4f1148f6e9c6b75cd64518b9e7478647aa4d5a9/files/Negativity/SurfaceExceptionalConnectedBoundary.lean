import Mathlib.Topology.Connected.Clopen

/-! In a connected fiber, a nonempty proper closed support has a frontier
point. This is a topological step only; connectedness of the exceptional
fiber and the passage to its irreducible curve components remain separate. -/

open Set TopologicalSpace

namespace Negativity

theorem exists_support_frontier_point
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (S : Set T) (hclosed : IsClosed S)
    (hne : S.Nonempty) (hproper : S ≠ univ) :
    (S ∩ closure Sᶜ).Nonempty := by
  by_contra h
  have hdisj : Disjoint S (closure Sᶜ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    exact Set.not_nonempty_iff_eq_empty.mp h
  have hclosure : closure Sᶜ ⊆ Sᶜ := by
    intro t ht htS
    exact Set.disjoint_left.mp hdisj htS ht
  have hcomplClosed : IsClosed Sᶜ := isClosed_of_closure_subset hclosure
  have hclopen : IsClopen S :=
    ⟨hclosed, by simpa using hcomplClosed.isOpen_compl⟩
  rcases isClopen_iff.mp hclopen with he | he
  · exact hne.ne_empty he
  · exact hproper he

end Negativity
