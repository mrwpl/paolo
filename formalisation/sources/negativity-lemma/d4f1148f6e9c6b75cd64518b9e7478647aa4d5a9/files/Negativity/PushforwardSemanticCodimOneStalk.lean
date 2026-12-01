import Negativity.PushforwardSemanticStalkOverring
import Negativity.LocalDVRRigidity
import Negativity.DegreeNormalCodimOneUnit

/-! For a birational map to a normal scheme, the actual map on local rings
is an isomorphism at every source point above a codimension-one target point.
This uses valuation-ring rigidity inside the common function field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem birationalMorphism_codimOne_stalkMap_bijective
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (y : Y) (hx : coheight (f.base y) = 1) :
    Function.Bijective (f.stalkMap y).hom := by
  let R := X.presheaf.stalk (f.base y)
  let S := Y.presheaf.stalk y
  let K := X.functionField
  letI : IsDiscreteValuationRing R :=
    normalScheme_codimOne_stalk_isDVR X hnormal (f.base y) hx
  letI : ValuationRing R := inferInstance
  letI : IsLocalHom (f.stalkMap y).hom := inferInstance
  exact local_overring_of_valuation_ring_bijective
    (f.stalkMap y).hom (birationalMorphism_stalkToTargetField f hf y)
    (birationalMorphism_stalkToTargetField_injective f hf y)
    (birationalMorphism_stalkToTargetField_comp_stalkMap f hf y)

theorem birationalMorphism_codimOne_stalkMap_isIso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (y : Y) (hx : coheight (f.base y) = 1) :
    IsIso (f.stalkMap y) :=
  (ConcreteCategory.isIso_iff_bijective (f.stalkMap y)).mpr
    (birationalMorphism_codimOne_stalkMap_bijective hnormal f hf y hx)

end Negativity
