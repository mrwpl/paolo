import Negativity.DegreeNormalCodimOneUnit
import Negativity.TargetInterface

/-!
The target's normal-variety hypotheses supply the codimension-one DVR input
to the proper-birational isomorphism-over-codimension-one argument.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem normalVariety_codimOne_stalk_isDVR
    {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsNormalVariety sX]
    (x : X) (hx : Order.coheight x = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk x) :=
  normalScheme_codimOne_stalk_isDVR X
    (IsNormalVariety.integrallyClosed_stalk sX) x hx

end Negativity
