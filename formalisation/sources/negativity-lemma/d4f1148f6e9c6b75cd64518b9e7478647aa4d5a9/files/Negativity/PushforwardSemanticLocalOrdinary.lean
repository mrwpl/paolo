import Negativity.PushforwardSemanticLocalCodim
import Negativity.PushforwardSemanticLocalCoefficient

/-!
The ordinary birational Weil-pushforward coefficient formula on an actual
isomorphism neighborhood, with no separate degree or codimension premise.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem pushforwardCycle_apply_on_isomorphism_neighborhood
    {Y X : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f]
    (V : X.Opens) [IsIso (f ∣_ V)] (D : QWeilDivisor Y)
    (y : Y) (hy : f.base y ∈ V) :
    (pushforwardCycle f D) (f.base y) = (D : AlgebraicCycle Y ℚ) y :=
  pushforwardCycle_apply_of_isIso_morphismRestrict f V D y hy
    (coheight_eq_of_isIso_morphismRestrict f V y hy)

end Negativity
