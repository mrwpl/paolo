import Negativity.NegativityReductionSupportSpecialization
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.JacobsonSpace

/-! Over a field, the support of an effective Cartier divisor contains a
closed specialization of each of its points. If the original point lies
over a closed base point, the specialization stays in the same fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_closed_support_point_in_fiber
    {k : Type u} [Field k]
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : X.Opens)
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (x : X) (hxclosed : IsClosed ({x} : Set X)) (hxU : x ∈ U)
    (z : Y) (hzx : f.base z = x)
    (hzSupp : z ∈ P.effectiveSupport) :
    ∃ z' : Y, IsClosed ({z'} : Set Y) ∧ f.base z' = x ∧
      z' ∈ P.effectiveSupport ∧ z' ∈ closure ({z} : Set Y) := by
  letI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace sY
  obtain ⟨z', hz'cl, hz'closed⟩ :=
    nonempty_inter_closedPoints
      (Z := closure ({z} : Set Y))
      ⟨z, subset_closure (by simp)⟩
      isClosed_closure.isLocallyClosed
  have hspec : z ⤳ z' := specializes_iff_mem_closure.mpr hz'cl
  have hxs : x ⤳ f.base z' := by
    rw [← hzx]
    exact hspec.map f.continuous
  have hz'x : f.base z' = x := by
    have hmem : f.base z' ∈ ({x} : Set X) :=
      hxclosed.closure_eq ▸ specializes_iff_mem_closure.mp hxs
    exact Set.mem_singleton_iff.mp hmem
  have hz'V : z' ∈ f ⁻¹ᵁ U := by
    change f.base z' ∈ U
    rw [hz'x]
    exact hxU
  exact ⟨z', hz'closed, hz'x,
    P.effectiveSupport_specialization_closed_on_open
      hnormalY (f ⁻¹ᵁ U) heffV z z' hspec hzSupp hz'V, hz'cl⟩

end Negativity
