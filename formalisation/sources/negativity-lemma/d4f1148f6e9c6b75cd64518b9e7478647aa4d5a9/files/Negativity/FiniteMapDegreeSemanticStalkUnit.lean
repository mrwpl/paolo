import Negativity.FiniteMapDegreeSemanticStalkField
import Negativity.FiniteMapDegreeSemanticSignedPower

/-! Pullback of a target local unit has zero source order. This uses
the actual stalk map and the generic-field compatibility square. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem dominant_schemeOrd_pullback_stalkUnit
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsLocallyNoetherian C]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (x : C) (v : (B.presheaf.stalk (f x))ˣ) :
    C.ord (dominantFunctionFieldHom f hmap
      (algebraMap (B.presheaf.stalk (f x)) B.functionField (v : _))) x = 0 := by
  by_cases hx : coheight x = 1
  · letI : Ring.KrullDimLE 1 (C.presheaf.stalk x) :=
      krullDimLE_of_coheight_le hx.le
    have hunitS : IsUnit
        ((f.stalkMap x).hom (v : B.presheaf.stalk (f x))) :=
      v.isUnit.map (f.stalkMap x).hom
    have hunit : IsUnit
        (algebraMap (C.presheaf.stalk x) C.functionField
          ((f.stalkMap x).hom (v : B.presheaf.stalk (f x)))) :=
      hunitS.map
        (algebraMap (C.presheaf.stalk x) C.functionField)
    have hfield := dominantFunctionFieldHom_stalk_apply f hmap x
      (v : B.presheaf.stalk (f x))
    have hne : dominantFunctionFieldHom f hmap
        (algebraMap (B.presheaf.stalk (f x)) B.functionField (v : _)) ≠ 0 := by
      rw [hfield]
      exact hunit.ne_zero
    rw [(C.ord_eq_iff hx hne).2]
    change Ring.ordFrac (C.presheaf.stalk x)
      (dominantFunctionFieldHom f hmap
        (algebraMap (B.presheaf.stalk (f x)) B.functionField (v : _))) = 1
    rw [hfield]
    exact Ring.ordFrac_of_isUnit hunitS
  · exact C.ord_eq_zero_of_coheight_neq_one hx _

end Negativity
