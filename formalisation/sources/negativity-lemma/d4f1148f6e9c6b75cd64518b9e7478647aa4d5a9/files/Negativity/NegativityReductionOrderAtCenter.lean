import Negativity.ProjectivitySemanticRegularOrder
import Negativity.DegreeNormalCodimOneUnit

/-! A base local function vanishing at the center of a codimension-one
source point has strictly positive order after pullback to the normal source.
This is the local algebra input for selecting a principal-adjustment ratio. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem normalScheme_ord_pos_of_nonunit_stalk_element
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (y : Y) (hy : coheight y = 1)
    (a : Y.presheaf.stalk y) (ha : a ≠ 0) (hnotunit : ¬ IsUnit a) :
    0 < Y.ord (algebraMap (Y.presheaf.stalk y) Y.functionField a) y := by
  letI : IsDiscreteValuationRing (Y.presheaf.stalk y) :=
    normalScheme_codimOne_stalk_isDVR Y hnormalY y hy
  have hh : algebraMap (Y.presheaf.stalk y) Y.functionField a ≠ 0 := by
    intro hzero
    apply ha
    exact (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField)
      (by simpa using hzero)
  have hnonneg : 0 ≤ Y.ord (algebraMap (Y.presheaf.stalk y) Y.functionField a) y :=
    ord_nonneg_of_mem_stalkRegularSubring Y _ hh y hy ⟨a, rfl⟩
  have hunit : IsUnit a ↔
      Y.ord (algebraMap (Y.presheaf.stalk y) Y.functionField a) y = 0 := by
    rw [Y.ord_eq_iff hy hh]
    change IsUnit a ↔
      Ring.ordFrac (Y.presheaf.stalk y)
        (algebraMap (Y.presheaf.stalk y) Y.functionField a) = 1
    exact Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing
  have hne : Y.ord (algebraMap (Y.presheaf.stalk y) Y.functionField a) y ≠ 0 := by
    intro hz
    exact hnotunit (hunit.mpr hz)
  omega

theorem normalScheme_ord_pos_of_pulled_base_nonunit
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) (y : Y) (hy : coheight y = 1)
    (a : X.presheaf.stalk (f.base y)) (ha : ¬ IsUnit a)
    (h : Y.functionField) (hh : h ≠ 0)
    (heq : h = algebraMap (Y.presheaf.stalk y) Y.functionField
      (f.stalkMap y a)) :
    0 < Y.ord h y := by
  have hnotunit : ¬ IsUnit (f.stalkMap y a) := by
    intro hu
    exact ha ((isUnit_map_iff (f.stalkMap y).hom a).mp hu)
  have hnonzero : f.stalkMap y a ≠ 0 := by
    intro haz
    apply hh
    rw [heq, haz, map_zero]
  rw [heq]
  exact normalScheme_ord_pos_of_nonunit_stalk_element
    Y hnormalY y hy (f.stalkMap y a) hnonzero hnotunit

end Negativity
