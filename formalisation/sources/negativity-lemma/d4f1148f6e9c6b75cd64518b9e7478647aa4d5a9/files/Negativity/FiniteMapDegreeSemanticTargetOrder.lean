import Negativity.FiniteMapDegreeSemanticDVRDecomp
import Negativity.FiniteMapDegreeSemanticStalkOrd
import Negativity.FiniteMapDegreeSemanticSignedPower

/-! The exponent in the local DVR decomposition is exactly the
target curve's signed order of vanishing. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem schemeOrd_algebraMap_stalkUnit
    (B : Scheme.{u}) [IsIntegral B] [IsLocallyNoetherian B]
    (y : B) (v : (B.presheaf.stalk y)ˣ) :
    B.ord (algebraMap (B.presheaf.stalk y) B.functionField (v : _)) y = 0 := by
  by_cases hy : coheight y = 1
  · letI : Ring.KrullDimLE 1 (B.presheaf.stalk y) :=
      krullDimLE_of_coheight_le hy.le
    have hunit : IsUnit
        (algebraMap (B.presheaf.stalk y) B.functionField (v : _)) :=
      v.isUnit.map (algebraMap (B.presheaf.stalk y) B.functionField)
    apply (B.ord_eq_iff hy hunit.ne_zero).2
    change Ring.ordFrac (B.presheaf.stalk y)
      (algebraMap (B.presheaf.stalk y) B.functionField (v : _)) = 1
    exact Ring.ordFrac_of_isUnit v.isUnit
  · exact B.ord_eq_zero_of_coheight_neq_one hy _

theorem normalCurve_ord_unit_uniformizer_zpow
    (B : Scheme.{u}) [IsIntegral B] [IsNoetherian B]
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (y : B) (hy : coheight y = 1)
    (π : B.presheaf.stalk y) (hπ : Irreducible π)
    (v : (B.presheaf.stalk y)ˣ) (n : ℤ) :
    B.ord (v • (algebraMap (B.presheaf.stalk y) B.functionField π) ^ n) y = n := by
  letI : IsDiscreteValuationRing (B.presheaf.stalk y) :=
    normalCurve_stalk_isDVR B hB hnormal y hy
  let ι := algebraMap (B.presheaf.stalk y) B.functionField
  have hπfield : ι π ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    apply IsFractionRing.injective (B.presheaf.stalk y) B.functionField
    simpa [ι] using hz
  have hunitfield : IsUnit (ι (v : B.presheaf.stalk y)) :=
    v.isUnit.map ι
  have hπord : B.ord (ι π) y = 1 := by
    rw [schemeOrd_algebraMap_stalk_eq_length B y hy π hπ.ne_zero]
    simp [IsDiscreteValuationRing.addVal_uniformizer hπ]
  change B.ord (ι (v : B.presheaf.stalk y) * (ι π) ^ n) y = n
  rw [B.ord_mul hunitfield.ne_zero (zpow_ne_zero n hπfield),
    schemeOrd_algebraMap_stalkUnit B y v,
    schemeOrd_zpow B (ι π) hπfield n y, hπord]
  simp

end Negativity
