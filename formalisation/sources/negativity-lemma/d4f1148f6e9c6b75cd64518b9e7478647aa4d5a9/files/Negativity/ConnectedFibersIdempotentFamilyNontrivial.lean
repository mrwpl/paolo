import Negativity.ConnectedFibersIdempotentFamily
import Negativity.ConnectedFibersIdempotentNontrivial

/-!
The compatible indicator family remains nontrivial: its zeroth component is
the indicator of a nonempty clopen partition of the special fiber.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

theorem infinitesimalClopenOpen_nonempty
    (U : (infinitesimalFiber R I f 0).Opens) [Nonempty U]
    (n : ℕ) : Nonempty (infinitesimalClopenOpen R I f n U) := by
  let q : U := Classical.choice (inferInstance : Nonempty U)
  exact ⟨⟨infinitesimalFiberInclusion R I f (Nat.zero_le n) q.1,
    ⟨q.1, q.2, rfl⟩⟩⟩

theorem infinitesimalIndicatorFamily_nontrivial
    (U V : (infinitesimalFiber R I f 0).Opens)
    [Nonempty U] [Nonempty V]
    (hdisj : U ⊓ V = ⊥) (hcover : U ⊔ V = ⊤) :
    infinitesimalIndicatorFamily R I f U V hdisj hcover ≠ 0 ∧
      infinitesimalIndicatorFamily R I f U V hdisj hcover ≠ 1 := by
  letI : Nonempty (infinitesimalClopenOpen R I f 0 U) :=
    infinitesimalClopenOpen_nonempty R I f U 0
  letI : Nonempty (infinitesimalClopenOpen R I f 0 V) :=
    infinitesimalClopenOpen_nonempty R I f V 0
  constructor
  · intro hzero
    have h0 := congrArg
      (fun a : infinitesimalH0Limit R I f => a.val 0) hzero
    change disjointOpenIndicator (infinitesimalFiber R I f 0)
      (infinitesimalClopenOpen R I f 0 U)
      (infinitesimalClopenOpen R I f 0 V)
      (infinitesimalClopenOpen_disj R I f U V hdisj 0)
      (infinitesimalClopenOpen_cover R I f U V hcover 0) = 0 at h0
    exact (disjointOpenIndicator_ne_zero _ _ _ _ _) h0
  · intro hone
    have h0 := congrArg
      (fun a : infinitesimalH0Limit R I f => a.val 0) hone
    change disjointOpenIndicator (infinitesimalFiber R I f 0)
      (infinitesimalClopenOpen R I f 0 U)
      (infinitesimalClopenOpen R I f 0 V)
      (infinitesimalClopenOpen_disj R I f U V hdisj 0)
      (infinitesimalClopenOpen_cover R I f U V hcover 0) = 1 at h0
    exact (disjointOpenIndicator_ne_one _ _ _ _ _) h0

end Negativity
