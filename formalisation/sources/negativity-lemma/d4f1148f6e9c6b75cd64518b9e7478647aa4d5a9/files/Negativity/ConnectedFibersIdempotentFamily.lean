import Negativity.ConnectedFibersIdempotentImageOpen
import Negativity.ConnectedFibersFormalH0Limit
import Negativity.ConnectedFibersFormalTowerFunctorial

/-!
The clopen indicator of the special fiber extends, canonically and
compatibly, to every actual infinitesimal neighborhood. This is the
idempotent on the right side of formal functions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

noncomputable def infinitesimalClopenOpen (n : ℕ)
    (U : (infinitesimalFiber R I f 0).Opens) :
    (infinitesimalFiber R I f n).Opens :=
  homeomorphicImageOpen
    (infinitesimalFiberInclusion R I f (Nat.zero_le n))
    (infinitesimalFiberInclusion_isHomeomorph R I f (Nat.zero_le n)) U

theorem infinitesimalClopenOpen_disj
    (U V : (infinitesimalFiber R I f 0).Opens)
    (hdisj : U ⊓ V = ⊥) (n : ℕ) :
    infinitesimalClopenOpen R I f n U ⊓
      infinitesimalClopenOpen R I f n V = ⊥ :=
  homeomorphicImageOpen_disj _ _ U V hdisj

theorem infinitesimalClopenOpen_cover
    (U V : (infinitesimalFiber R I f 0).Opens)
    (hcover : U ⊔ V = ⊤) (n : ℕ) :
    infinitesimalClopenOpen R I f n U ⊔
      infinitesimalClopenOpen R I f n V = ⊤ :=
  homeomorphicImageOpen_cover _ _ U V hcover

theorem infinitesimalClopenOpen_restrict
    (U : (infinitesimalFiber R I f 0).Opens)
    {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalFiberInclusion R I f hmn ⁻¹ᵁ
      infinitesimalClopenOpen R I f n U =
      infinitesimalClopenOpen R I f m U := by
  apply preimage_homeomorphicImageOpen_triangle
    (infinitesimalFiberInclusion R I f (Nat.zero_le m))
    (infinitesimalFiberInclusion R I f (Nat.zero_le n))
    (infinitesimalFiberInclusion R I f hmn)
    (infinitesimalFiberInclusion_isHomeomorph R I f (Nat.zero_le m))
    (infinitesimalFiberInclusion_isHomeomorph R I f (Nat.zero_le n))
  simpa using infinitesimalFiberInclusion_comp R I f (Nat.zero_le m) hmn

noncomputable def infinitesimalIndicatorFamily
    (U V : (infinitesimalFiber R I f 0).Opens)
    (hdisj : U ⊓ V = ⊥) (hcover : U ⊔ V = ⊤) :
    infinitesimalH0Limit R I f := by
  refine ⟨fun n => disjointOpenIndicator (infinitesimalFiber R I f n)
    (infinitesimalClopenOpen R I f n U)
    (infinitesimalClopenOpen R I f n V)
    (infinitesimalClopenOpen_disj R I f U V hdisj n)
    (infinitesimalClopenOpen_cover R I f U V hcover n), ?_⟩
  intro m n hmn
  change (infinitesimalFiberInclusion R I f hmn).appTop
    (disjointOpenIndicator (infinitesimalFiber R I f n)
      (infinitesimalClopenOpen R I f n U)
      (infinitesimalClopenOpen R I f n V)
      (infinitesimalClopenOpen_disj R I f U V hdisj n)
      (infinitesimalClopenOpen_cover R I f U V hcover n)) = _
  have h := disjointOpenIndicator_appTop
    (infinitesimalFiberInclusion R I f hmn)
    (infinitesimalClopenOpen R I f n U)
    (infinitesimalClopenOpen R I f n V)
    (infinitesimalClopenOpen_disj R I f U V hdisj n)
    (infinitesimalClopenOpen_cover R I f U V hcover n)
  simpa only [infinitesimalClopenOpen_restrict] using h

theorem infinitesimalIndicatorFamily_idempotent
    (U V : (infinitesimalFiber R I f 0).Opens)
    (hdisj : U ⊓ V = ⊥) (hcover : U ⊔ V = ⊤) :
    IsIdempotentElem (infinitesimalIndicatorFamily R I f U V hdisj hcover) := by
  apply Subtype.ext
  funext n
  change IsIdempotentElem
    (disjointOpenIndicator (infinitesimalFiber R I f n)
      (infinitesimalClopenOpen R I f n U)
      (infinitesimalClopenOpen R I f n V)
      (infinitesimalClopenOpen_disj R I f U V hdisj n)
      (infinitesimalClopenOpen_cover R I f U V hcover n))
  exact disjointOpenIndicator_idempotent _ _ _ _ _

end Negativity
