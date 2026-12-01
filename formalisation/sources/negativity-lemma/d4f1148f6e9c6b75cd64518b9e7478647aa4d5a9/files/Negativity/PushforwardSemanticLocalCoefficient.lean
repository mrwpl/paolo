import Negativity.PushforwardSemanticIso
import Negativity.PushforwardSemanticLocalResidue

/-!
On an actual isomorphism neighborhood, ordinary Weil pushforward preserves
the prime coefficient. The remaining birational input is to construct that
neighborhood at codimension-one normal target points (Stacks 33.17.3).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem pushforwardCycle_apply_of_isIso_morphismRestrict
    {Y X : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f]
    (V : X.Opens) [IsIso (f ∣_ V)] (D : QWeilDivisor Y)
    (y : Y) (hy : f.base y ∈ V)
    (hcodim : Order.coheight y = Order.coheight (f.base y)) :
    (pushforwardCycle f D) (f.base y) = (D : AlgebraicCycle Y ℚ) y := by
  have hunique : ∀ z : Y, f.base z = f.base y → z = y := by
    intro z hz
    obtain ⟨y', hy', hu⟩ :=
      existsUnique_preimage_of_isIso_morphismRestrict f V (f.base y) hy
    exact (hu z hz).trans (hu y rfl).symm
  letI : IsIso (f.residueFieldMap y) :=
    isIso_residueFieldMap_of_isIso_morphismRestrict f V y hy
  exact pushforwardCycle_apply_of_singleton_iso f D y (f.base y) rfl
    hunique hcodim

end Negativity
