import Negativity.DegreeAffineHartogsUnit

/-! Local Hartogs unit criterion for rational functions on a normal
integral locally Noetherian scheme. This turns codimension-one order
vanishing on an open neighborhood into an actual regular unit near the
chosen point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem normalScheme_regularUnitAt_of_ord_zero_on_open
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens) (x : Y) (hxV : x ∈ V)
    (hord : ∀ z : Y, z ∈ V → coheight z = 1 → Y.ord h z = 0) :
    IsRegularUnitAt h x := by
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset hxV
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  let R := Γ(Y, U)
  let K := Y.functionField
  haveI : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  obtain ⟨a, b, hb0, hab⟩ := IsFractionRing.div_surjective R h
  have hb : b ≠ 0 := by
    exact (mem_nonZeroDivisors_iff_ne_zero).mp hb0
  have ha : a ≠ 0 := by
    intro haz
    apply hh
    rw [← hab, haz, map_zero, zero_div]
  have hordU : ∀ z : Y, ∀ hzU : z ∈ U, coheight z = 1 →
      Y.ord (Y.germToFunctionField U a /
        Y.germToFunctionField U b) z = 0 := by
    intro z hz hz1
    change Y.ord (algebraMap R K a / algebraMap R K b) z = 0
    rw [hab]
    exact hord z (hUV hz) hz1
  obtain ⟨v, hv⟩ :=
    affine_order_zero_gives_regular_unit hnormal U hU a b ha hb hordU
  refine ⟨U, hxU, v, v.isUnit, ?_⟩
  change algebraMap R K v = h
  exact hv.symm.trans hab

end Negativity
