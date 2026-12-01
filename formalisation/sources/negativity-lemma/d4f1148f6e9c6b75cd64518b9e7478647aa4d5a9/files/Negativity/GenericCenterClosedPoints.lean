import Mathlib.Topology.JacobsonSpace

/-!
In a Jacobson fiber, both sides of a closed-support crossing inside one
irreducible component contain closed points of the whole fiber. These are
the two points required by the pinned Stacks curve-through-points theorem.
-/

noncomputable section

open Set TopologicalSpace

namespace Negativity

theorem exists_closed_points_crossing_component
    {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    (Z S : Set T) (hZ : IsClosed Z) (hS : IsClosed S)
    (hZS : (Z ∩ S).Nonempty) (hZout : (Z ∩ Sᶜ).Nonempty) :
    ∃ p q : T, p ∈ Z ∧ p ∈ S ∧ IsClosed ({p} : Set T) ∧
      q ∈ Z ∧ q ∉ S ∧ IsClosed ({q} : Set T) ∧ p ≠ q := by
  obtain ⟨p, hpZS, hpclosed⟩ :=
    nonempty_inter_closedPoints hZS
      (hZ.inter hS).isLocallyClosed
  obtain ⟨q, hqZout, hqclosed⟩ :=
    nonempty_inter_closedPoints hZout
      (hZ.isLocallyClosed.inter hS.isOpen_compl.isLocallyClosed)
  refine ⟨p, q, hpZS.1, hpZS.2, hpclosed, hqZout.1, ?_, hqclosed, ?_⟩
  · exact hqZout.2
  · intro hpq
    exact hqZout.2 (hpq ▸ hpZS.2)

end Negativity
