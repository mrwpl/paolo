import Negativity.NegativityReductionCurveOrderPositive
import Negativity.DegreeSemanticGenericRegularPullback

/-! A pulled local Cartier equation has positive order at a curve point
where its actual pulled stalk germ is a nonunit. This remains true for a
singular integral curve because order is quotient-module length. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem pullbackRegularUnitAt_generic_order_pos_of_nonunit_germ
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    [IsLocallyNoetherian C]
    (i : C ⟶ Y) (c : C) (hc : coheight c = 1)
    (h : Y.functionField)
    (hunit : IsRegularUnitAt h (i.base (genericPoint C)))
    (U : Y.Opens) (hy : i.base c ∈ U) (a : Γ(Y, U))
    (ha : (letI : Nonempty U := ⟨⟨i.base c, hy⟩⟩
      Y.germToFunctionField U a) = h)
    (hnotunit : ¬ IsUnit (i.stalkMap c
      (Y.presheaf.germ U (i.base c) hy a))) :
    0 < C.ord (pullbackRegularUnitAt i (genericPoint C) h hunit) c := by
  obtain ⟨V, hv, b, _, hb, hvalue⟩ :=
    pullbackRegularUnitAt_spec i (genericPoint C) h hunit
  letI : Nonempty U := ⟨⟨i.base c, hy⟩⟩
  letI : Nonempty V := ⟨⟨i.base (genericPoint C), hv⟩⟩
  let t : C.presheaf.stalk c :=
    i.stalkMap c (Y.presheaf.germ U (i.base c) hy a)
  have hterm : pullbackRegularUnitAt i (genericPoint C) h hunit =
      algebraMap (C.presheaf.stalk c) C.functionField t := by
    calc
      _ = regularGermImage i (genericPoint C) V hv b := hvalue
      _ = regularGermImage i c U hy a :=
        (regularGermImage_eq_of_sameRational_differentPoints
          i c (genericPoint C) U V hy hv a b (ha.trans hb.symm)).symm
      _ = _ := rfl
  have ht0 : t ≠ 0 := by
    intro hz
    apply pullbackRegularUnitAt_ne_zero i (genericPoint C) h hunit
    rw [hterm, hz, map_zero]
  rw [hterm]
  exact scheme_ord_pos_of_nonzero_nonunit_stalk_element
    C c hc t ht0 hnotunit

end Negativity
