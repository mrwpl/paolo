import Negativity.PushforwardSemanticCodimOneFiber

/-! Proper birational maps to normal schemes are finite over a neighborhood
of each codimension-one target point. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem birationalMorphism_codimOne_exists_finiteNeighborhood
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (x : X) (hx : coheight x = 1) :
    ∃ V : X.Opens, x ∈ V ∧ IsFinite (f ∣_ V) :=
  exists_isFinite_morphismRestrict_of_finite_preimage_singleton f x
    (birationalMorphism_codimOne_finiteFiber hnormal f hf x hx)

end Negativity
