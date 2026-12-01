import Negativity.ConnectedFibersFormalTopology
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
At a closed point of an affine base, the zeroth infinitesimal fiber and the
usual residue-field fiber have the same underlying topological space.  Their
structure sheaves need not be definitionally equal; the homeomorphism is the
only comparison required to transfer connectedness.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

set_option backward.isDefEq.respectTransparency false in
theorem zeroLocus_closed_point (x : Spec (.of R))
    (hx : IsClosed ({x} : Set (Spec (.of R)))) :
    PrimeSpectrum.zeroLocus (x.asIdeal : Set R) = {x} := by
  have hclosure : closure ({x} : Set (Spec (.of R))) =
      PrimeSpectrum.zeroLocus (x.asIdeal : Set R) :=
    PrimeSpectrum.closure_singleton x
  exact hclosure.symm.trans hx.closure_eq

theorem range_infinitesimalFiberMap_closed_point (x : Spec (.of R))
    (hx : IsClosed ({x} : Set (Spec (.of R)))) :
    Set.range (infinitesimalFiberMap R x.asIdeal f 0) = f ⁻¹' {x} := by
  rw [range_infinitesimalFiberMap, zeroLocus_closed_point R x hx]
  rfl

/-- The zeroth thickening and the actual scheme-theoretic fiber at a closed
affine point are homeomorphic, both mapping onto the same subset of `X`. -/
noncomputable def infinitesimalFiberZeroHomeoFiber (x : Spec (.of R))
    (hx : IsClosed ({x} : Set (Spec (.of R)))) :
    infinitesimalFiber R x.asIdeal f 0 ≃ₜ f.fiber x :=
  ((infinitesimalFiberMap R x.asIdeal f 0).isClosedEmbedding.isEmbedding.toHomeomorph).trans
    ((Homeomorph.setCongr (range_infinitesimalFiberMap_closed_point R f x hx)).trans
      (f.fiberHomeo x).symm)

theorem preconnected_infinitesimalFiberZero_iff_fiber (x : Spec (.of R))
    (hx : IsClosed ({x} : Set (Spec (.of R)))) :
    PreconnectedSpace (infinitesimalFiber R x.asIdeal f 0) ↔
      PreconnectedSpace (f.fiber x) := by
  let e := infinitesimalFiberZeroHomeoFiber R f x hx
  constructor
  · intro h
    letI : PreconnectedSpace (infinitesimalFiber R x.asIdeal f 0) := h
    apply preconnectedSpace_iff_univ.mpr
    have hi := isPreconnected_range e.continuous
    simpa only [e.surjective.range_eq] using hi
  · intro h
    letI : PreconnectedSpace (f.fiber x) := h
    apply preconnectedSpace_iff_univ.mpr
    have hi := isPreconnected_range e.symm.continuous
    simpa only [e.symm.surjective.range_eq] using hi

end Negativity
