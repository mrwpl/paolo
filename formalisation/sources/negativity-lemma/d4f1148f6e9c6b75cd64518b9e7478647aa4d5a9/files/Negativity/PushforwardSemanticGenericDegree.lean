import Negativity.PushforwardSemanticGenericStalk
import Negativity.PushforwardSemanticIso

/-! The generic residue extension of the given birational morphism has
degree one. This is a direct consequence of its actual generic-stalk map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem birationalMorphism_generic_residueFieldMap_isIso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) :
    IsIso (f.residueFieldMap (genericPoint Y)) := by
  letI : IsIso (f.stalkMap (genericPoint Y)) :=
    birationalMorphism_generic_stalkMap_isIso f hf
  exact (IsLocalRing.ResidueField.mapEquiv
    (asIso (f.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv).toCommRingCatIso.isIso_hom

theorem birationalMorphism_generic_residueDegree_eq_one
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) :
    f.residueDegree (genericPoint Y) = 1 := by
  letI := birationalMorphism_generic_residueFieldMap_isIso f hf
  exact residueDegree_eq_one_of_isIso f (genericPoint Y)

end Negativity
