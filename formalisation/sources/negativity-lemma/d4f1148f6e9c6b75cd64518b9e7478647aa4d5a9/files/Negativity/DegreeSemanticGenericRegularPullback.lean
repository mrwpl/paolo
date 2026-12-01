import Negativity.DegreeSemanticAmbientEffectiveRegular
import Negativity.FiniteMapDegreeSemanticStalkOrd
import Negativity.CechPullback

/-! A rational function regular at the image of a curve point and a unit
at the image of the curve generic point pulls back to a regular rational
function at that point of the curve. This does not require the curve map
to be dominant. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem pullbackRegularUnitAt_generic_order_nonneg
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    [IsLocallyNoetherian C]
    (i : C ⟶ Y) (c : C) (hc : coheight c = 1)
    (h : Y.functionField)
    (hreg : h ∈ stalkRegularSubring Y (i.base c))
    (hunit : IsRegularUnitAt h (i.base (genericPoint C))) :
    0 ≤ C.ord (pullbackRegularUnitAt i (genericPoint C) h hunit) c := by
  obtain ⟨U, _, hu, a, ha⟩ :=
    exists_local_regular_representative Y hreg ⊤ trivial
  obtain ⟨V, hv, b, _, hb, hvalue⟩ :=
    pullbackRegularUnitAt_spec i (genericPoint C) h hunit
  letI : Nonempty U := ⟨⟨i.base c, hu⟩⟩
  letI : Nonempty V := ⟨⟨i.base (genericPoint C), hv⟩⟩
  let t : C.presheaf.stalk c :=
    i.stalkMap c (Y.presheaf.germ U (i.base c) hu a)
  have hterm : pullbackRegularUnitAt i (genericPoint C) h hunit =
      algebraMap (C.presheaf.stalk c) C.functionField t := by
    calc
      _ = regularGermImage i (genericPoint C) V hv b := hvalue
      _ = regularGermImage i c U hu a :=
        (regularGermImage_eq_of_sameRational_differentPoints
          i c (genericPoint C) U V hu hv a b (ha.trans hb.symm)).symm
      _ = _ := rfl
  have ht : t ≠ 0 := by
    intro hz
    apply pullbackRegularUnitAt_ne_zero i (genericPoint C) h hunit
    rw [hterm, hz, map_zero]
  rw [hterm, schemeOrd_algebraMap_stalk_eq_length C c hc t ht]
  exact Int.ofNat_nonneg _

end Negativity
