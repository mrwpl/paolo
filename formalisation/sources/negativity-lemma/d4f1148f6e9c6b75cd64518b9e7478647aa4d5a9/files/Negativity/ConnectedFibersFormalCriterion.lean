import Negativity.ConnectedFibersFormalCompletion
import Negativity.ConnectedFibersClosedFiberTopology
import Negativity.ConnectedFibersIdempotentDisconnectedFamily
import Negativity.ConnectedFibersIdempotentObstruction

/-!
The exact connected-fiber consequence of surjectivity in the H⁰ theorem on
formal functions.  The comparison map, source and target are genuine; its
surjectivity is deliberately an explicit premise, still to be proved from
properness and the known affine-section equality.
-/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R))

theorem preconnected_closed_fiber_of_completion_surjective
    (x : Spec (.of R)) (hx : IsClosed ({x} : Set (Spec (.of R))))
    (hformal : Function.Surjective (completionToH0Limit R x.asIdeal f)) :
    PreconnectedSpace (f.fiber x) := by
  by_contra hdisc
  have hdisc0 : ¬ PreconnectedSpace
      (infinitesimalFiber R x.asIdeal f 0) := by
    intro hconn0
    exact hdisc ((preconnected_infinitesimalFiberZero_iff_fiber R f x hx).mp hconn0)
  obtain ⟨e, he, he0, he1⟩ :=
    exists_nontrivial_idempotent_in_infinitesimalH0Limit R x.asIdeal f hdisc0
  haveI : x.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  rcases idempotent_eq_zero_or_one_of_maximal_completion_surjection
      R x.asIdeal (infinitesimalH0Limit R x.asIdeal f)
      (completionToH0Limit R x.asIdeal f) hformal e he with h | h
  · exact he0 h
  · exact he1 h

end Negativity
