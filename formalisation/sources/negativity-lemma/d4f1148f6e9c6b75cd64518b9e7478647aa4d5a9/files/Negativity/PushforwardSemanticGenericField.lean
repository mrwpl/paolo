import Negativity.PushforwardSemanticGenericStalk

/-! The actual generic-stalk isomorphism of a birational morphism induces
the canonical equivalence of source and target function fields. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

def birationalMorphism_functionFieldEquiv
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) :
    X.functionField ≃+* Y.functionField := by
  have hgen : f.base (genericPoint Y) = genericPoint X :=
    birationalMorphism_maps_genericPoint f hf
  letI : IsIso (f.stalkMap (genericPoint Y)) :=
    birationalMorphism_generic_stalkMap_isIso f hf
  let φ : X.presheaf.stalk (genericPoint X) ⟶
      Y.presheaf.stalk (genericPoint Y) :=
    (X.presheaf.stalkCongr (.of_eq hgen.symm)).hom ≫
      f.stalkMap (genericPoint Y)
  haveI : IsIso φ := by
    dsimp [φ]
    infer_instance
  exact (asIso φ).commRingCatIsoToRingEquiv

end Negativity
