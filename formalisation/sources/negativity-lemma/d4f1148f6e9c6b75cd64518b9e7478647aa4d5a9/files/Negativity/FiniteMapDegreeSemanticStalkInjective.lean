import Negativity.FiniteMapDegreeSemanticStalkField

/-! A dominant morphism of integral schemes is injective on all
actual local rings, via its genuine generic field embedding. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominant_stalkMap_injective
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (x : C) :
    Function.Injective (f.stalkMap x).hom := by
  intro a b hab
  apply IsFractionRing.injective (B.presheaf.stalk (f x)) B.functionField
  apply dominantFunctionFieldHom_injective f hmap
  rw [dominantFunctionFieldHom_stalk_apply f hmap x a,
    dominantFunctionFieldHom_stalk_apply f hmap x b,
    hab]

end Negativity
