import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! A proper morphism sends the closure of a point onto a closed set
containing the closure of its image. This gives the actual incidence of a
horizontal strict transform with a fiber over a specialization of its
target prime. -/

noncomputable section

open AlgebraicGeometry Set TopologicalSpace

namespace Negativity

universe u

theorem proper_preimage_specialization_in_point_closure
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (y : Y) (x : X)
    (hx : x ∈ closure ({f.base y} : Set X)) :
    ∃ z : Y, z ∈ closure ({y} : Set Y) ∧ f.base z = x := by
  have hclosed : IsClosed (f.base '' closure ({y} : Set Y)) :=
    f.isClosedMap _ isClosed_closure
  have himage : f.base y ∈ f.base '' closure ({y} : Set Y) :=
    ⟨y, subset_closure (by simp), rfl⟩
  have hle : closure ({f.base y} : Set X) ≤
      f.base '' closure ({y} : Set Y) :=
    closure_minimal (by simpa using himage) hclosed
  obtain ⟨z, hz, hzx⟩ := hle hx
  exact ⟨z, hz, hzx⟩

end Negativity
