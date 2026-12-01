import Negativity.DegreeSemanticSignedOrderFiber
import Negativity.FiniteMapDegreeSemanticStalkField

/-! Pulling a rational stalk fraction through a dominant curve morphism
agrees with forming the fraction of its two actual stalk pullbacks. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

private theorem dominantFunctionFieldHom_stalkFraction_of_fiber
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y)
    (hmap : f (genericPoint X) = genericPoint Y)
    (y : X) (x : Y) (h : f y = x)
    (a b : Y.presheaf.stalk x) :
    let ψ : Y.presheaf.stalk x →+* X.presheaf.stalk y := by
      let g := (f.stalkMap y).hom
      rw [h] at g
      exact g
    dominantFunctionFieldHom f hmap
      ((algebraMap (Y.presheaf.stalk x) Y.functionField a) /
        (algebraMap (Y.presheaf.stalk x) Y.functionField b)) =
      (algebraMap (X.presheaf.stalk y) X.functionField (ψ a)) /
        (algebraMap (X.presheaf.stalk y) X.functionField (ψ b)) := by
  cases h
  change dominantFunctionFieldHom f hmap
      ((algebraMap (Y.presheaf.stalk (f y)) Y.functionField a) /
        (algebraMap (Y.presheaf.stalk (f y)) Y.functionField b)) =
    (algebraMap (X.presheaf.stalk y) X.functionField ((f.stalkMap y).hom a)) /
      (algebraMap (X.presheaf.stalk y) X.functionField ((f.stalkMap y).hom b))
  rw [map_div₀, dominantFunctionFieldHom_stalk_apply,
    dominantFunctionFieldHom_stalk_apply]

theorem normalizedCurve_stalkFraction_pullback
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (a b : C.presheaf.stalk x.1) :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    let Nscheme := normalizeScheme C
    let f := normalizeMap C
    letI : Surjective f := normalizeMap_surjective C
    letI : IsDominant f := inferInstance
    let hmap : f (genericPoint Nscheme) = genericPoint C :=
      dominant_map_genericPoint f
    let N := Nscheme.presheaf.stalk y.1.1
    let ψ : C.presheaf.stalk x.1 →+* N := by
      let g := (f.stalkMap y.1.1).hom
      rw [y.2] at g
      exact g
    dominantFunctionFieldHom f hmap
      ((algebraMap (C.presheaf.stalk x.1) C.functionField a) /
        (algebraMap (C.presheaf.stalk x.1) C.functionField b)) =
      (algebraMap N Nscheme.functionField (ψ a)) /
        (algebraMap N Nscheme.functionField (ψ b)) := by
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : Surjective (normalizeMap C) := normalizeMap_surjective C
  haveI : IsDominant (normalizeMap C) := inferInstance
  exact dominantFunctionFieldHom_stalkFraction_of_fiber
    (normalizeMap C) (dominant_map_genericPoint (normalizeMap C))
    y.1.1 x.1 y.2 a b

end Negativity
