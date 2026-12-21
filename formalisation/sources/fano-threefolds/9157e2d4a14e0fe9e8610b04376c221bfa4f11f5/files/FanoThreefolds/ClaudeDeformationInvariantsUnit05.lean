import FanoThreefolds.ClaudeDeformationInvariantsUnit01
import StacksFrontier.AlgebraicGeometry.Perfect.InvertibleFibreEulerConstant

/-!
# Unit 05: Euler characteristics of invertible sheaves are constant along a family

For an actual `FanoFamily` over a connected base, the Euler characteristic of the restriction
of an invertible sheaf on the total space to the actual rational fibres `fiberObject D.f p`
does not depend on the rational point. This uses the accepted Stacks results
(Tag 0B9T / 0BDJ, `eulerSum_eq_of_isPullback_of_isFlatOver`); nothing is assumed constant.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

/-- Constancy of `χ(X_p, H|_{X_p})` over the rational points of a connected base, for an
invertible sheaf `H` on the total space of an actual family. -/
theorem fanoFamily_eulerSum_eq {B : Scheme.{u}} {b : B ⟶ Spec (.of k)} (D : FanoFamily B b)
    [ConnectedSpace B] (H : D.total.Modules)
    (hH : Stacks.SheafOfModules.IsInvertible D.total.presheaf D.total.ringCatSheaf.2 H)
    (p q : Spec (.of k) ⟶ B) :
    eulerSum k (fiberObject D.f p).map ((Scheme.Modules.pullback (pullback.fst D.f p)).obj H) =
      eulerSum k (fiberObject D.f q).map
        ((Scheme.Modules.pullback (pullback.fst D.f q)).obj H) := by
  haveI := D.smooth
  haveI := D.proper
  obtain ⟨hfp, hflat⟩ := isFinitePresentation_and_isFlatOver_of_isInvertible D.f H hH
  exact eulerSum_eq_of_isPullback_of_isFlatOver D.f H hfp hflat p q
    (pullback.fst D.f p) (pullback.snd D.f p) (IsPullback.of_hasPullback D.f p)
    (pullback.fst D.f q) (pullback.snd D.f q) (IsPullback.of_hasPullback D.f q)

end FanoThreefolds.PanelF.Claude20261208
