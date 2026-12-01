import Negativity.PushforwardSemanticStalkEmbedding

/-! Every source local ring of a birational morphism embeds in the target
function field. The embedding extends the actual target-local-ring map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

def birationalMorphism_stalkToTargetField
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) (y : Y) :
    (Y.presheaf.stalk y) →+* X.functionField :=
  (birationalMorphism_functionFieldEquiv f hf).symm.toRingHom.comp
    (algebraMap (Y.presheaf.stalk y) Y.functionField)

theorem birationalMorphism_stalkToTargetField_injective
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) (y : Y) :
    Function.Injective (birationalMorphism_stalkToTargetField f hf y) := by
  exact (birationalMorphism_functionFieldEquiv f hf).symm.injective.comp
    (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField)

theorem birationalMorphism_stalkToTargetField_comp_stalkMap
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) (y : Y) :
    (birationalMorphism_stalkToTargetField f hf y).comp
      (f.stalkMap y).hom =
        algebraMap (X.presheaf.stalk (f.base y)) X.functionField := by
  ext r
  have h := birationalMorphism_stalk_field_compat f hf y r
  change (birationalMorphism_functionFieldEquiv f hf).symm
      (algebraMap (Y.presheaf.stalk y) Y.functionField (f.stalkMap y r)) =
    algebraMap (X.presheaf.stalk (f.base y)) X.functionField r
  rw [← h]
  exact (birationalMorphism_functionFieldEquiv f hf).symm_apply_apply _

end Negativity
