import Negativity.ProjectivitySemanticRegularOrder
import Negativity.DegreeNormalCodimOneUnit

/-! At a codimension-one point of a normal scheme, nonnegative scheme order
is equivalent to membership in the actual regular stalk subring. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem mem_stalkRegularSubring_of_ord_nonneg
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : Y.functionField) (hh : h ≠ 0)
    (z : Y) (hz : coheight z = 1)
    (hord : 0 ≤ Y.ord h z) :
    h ∈ stalkRegularSubring Y z := by
  let S := Y.presheaf.stalk z
  letI : IsDiscreteValuationRing S :=
    normalScheme_codimOne_stalk_isDVR Y hnormal z hz
  have hval : 1 ≤ Ring.ordFrac S h := (Y.le_ord_iff hz hh).mp hord
  rw [Ring.ordFrac_eq_valuation_inv] at hval
  have hnonzero : ((IsDiscreteValuationRing.maximalIdeal S).valuation Y.functionField) h ≠ 0 := by
    exact (Valuation.ne_zero_iff _).mpr hh
  have hle : ((IsDiscreteValuationRing.maximalIdeal S).valuation Y.functionField) h ≤ 1 :=
    (one_le_inv₀ (zero_lt_iff.mpr hnonzero)).mp hval
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hle
  exact ⟨a, ha⟩

theorem mem_stalkRegularSubring_iff_ord_nonneg
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : Y.functionField) (hh : h ≠ 0)
    (z : Y) (hz : coheight z = 1) :
    h ∈ stalkRegularSubring Y z ↔ 0 ≤ Y.ord h z := by
  exact ⟨ord_nonneg_of_mem_stalkRegularSubring Y h hh z hz,
    mem_stalkRegularSubring_of_ord_nonneg Y hnormal h hh z hz⟩

end Negativity
