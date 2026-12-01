import Negativity.ProjectivitySemanticAffineHartogs
import Negativity.DegreeSchemeHartogsUnit

/-! Hartogs' extension for regular rational functions on normal schemes:
no poles at codimension-one points of an open neighborhood implies genuine
regularity in every stalk of that neighborhood. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem normalScheme_mem_stalkRegularSubring_of_ord_nonneg_on_open
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : Y.functionField) (hh : h ≠ 0)
    (V : Y.Opens) (x : Y) (hxV : x ∈ V)
    (hord : ∀ z : Y, z ∈ V → coheight z = 1 → 0 ≤ Y.ord h z) :
    h ∈ stalkRegularSubring Y x := by
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset hxV
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  let R := Γ(Y, U)
  let K := Y.functionField
  haveI : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  obtain ⟨a, b, hb0, hab⟩ := IsFractionRing.div_surjective R h
  have hb : b ≠ 0 := (mem_nonZeroDivisors_iff_ne_zero).mp hb0
  have ha : a ≠ 0 := by
    intro haz
    apply hh
    rw [← hab, haz, map_zero, zero_div]
  have hordU : ∀ z : Y, ∀ hzU : z ∈ U, coheight z = 1 →
      0 ≤ Y.ord (Y.germToFunctionField U a /
        Y.germToFunctionField U b) z := by
    intro z hz hz1
    change 0 ≤ Y.ord (algebraMap R K a / algebraMap R K b) z
    rw [hab]
    exact hord z (hUV hz) hz1
  obtain ⟨v, hv⟩ :=
    affine_order_nonneg_gives_regular_section hnormal U hU a b ha hb hordU
  refine ⟨Y.presheaf.germ U x hxU v, ?_⟩
  rw [Y.algebraMap_germ_eq_germToFunctionField]
  exact hv.symm.trans hab

end Negativity
