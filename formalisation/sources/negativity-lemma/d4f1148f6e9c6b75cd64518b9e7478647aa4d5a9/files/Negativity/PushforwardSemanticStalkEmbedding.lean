import Negativity.PushforwardSemanticGenericField
import Mathlib.AlgebraicGeometry.FunctionField

/-! The birational function-field equivalence is compatible with the
actual local-ring map at every point. Consequently each source local ring
embeds into the target function field over the target local ring. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private theorem stalkSpecializes_congr_of_eq
    (X : Scheme.{u}) {x x' z : X} (e : x = x')
    (h : x ⤳ z) (h' : x' ⤳ z) :
    X.presheaf.stalkSpecializes h ≫
      (X.presheaf.stalkCongr (.of_eq e)).hom =
      X.presheaf.stalkSpecializes h' := by
  subst x'
  simp [TopCat.Presheaf.stalkCongr_hom]

theorem birationalMorphism_stalk_field_compat
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (y : Y) (r : X.presheaf.stalk (f.base y)) :
    (birationalMorphism_functionFieldEquiv f hf)
        (algebraMap (X.presheaf.stalk (f.base y)) X.functionField r) =
      algebraMap (Y.presheaf.stalk y) Y.functionField
        (f.stalkMap y r) := by
  let η := genericPoint Y
  have hgen : f.base η = genericPoint X :=
    birationalMorphism_maps_genericPoint f hf
  let hy : η ⤳ y := genericPoint_specializes y
  let hx : genericPoint X ⤳ f.base y := genericPoint_specializes (f.base y)
  let hfy : f.base η ⤳ f.base y := f.base.hom.map_specializes hy
  have htransport :
      X.presheaf.stalkSpecializes hx ≫
        (X.presheaf.stalkCongr (.of_eq hgen.symm)).hom =
      X.presheaf.stalkSpecializes hfy :=
    stalkSpecializes_congr_of_eq X hgen.symm hx hfy
  have hnat := f.stalkSpecializes_stalkMap η y hy
  change X.presheaf.stalkSpecializes hfy ≫ f.stalkMap η =
    f.stalkMap y ≫ Y.presheaf.stalkSpecializes hy at hnat
  change (X.presheaf.stalkSpecializes hx ≫
      (X.presheaf.stalkCongr (.of_eq hgen.symm)).hom ≫ f.stalkMap η) r =
    (f.stalkMap y ≫ Y.presheaf.stalkSpecializes hy) r
  rw [← Category.assoc, htransport, hnat]

end Negativity
