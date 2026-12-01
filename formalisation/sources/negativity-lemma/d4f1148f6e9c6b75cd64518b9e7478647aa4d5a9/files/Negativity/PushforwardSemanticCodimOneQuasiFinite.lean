import Negativity.PushforwardSemanticCodimOneStalk
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! A birational map to a normal target is quasi-finite at every point
above a codimension-one target point. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem birationalMorphism_codimOne_quasiFiniteAt
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (y : Y) (hx : coheight (f.base y) = 1) :
    f.QuasiFiniteAt y := by
  change (f.stalkMap y).hom.QuasiFinite
  have hb := birationalMorphism_codimOne_stalkMap_bijective hnormal f hf y hx
  exact RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective _ hb.2)

end Negativity
