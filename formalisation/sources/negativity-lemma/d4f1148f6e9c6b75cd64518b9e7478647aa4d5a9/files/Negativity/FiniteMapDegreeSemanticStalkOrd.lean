import Negativity.FiniteMapDegreeSemanticStalkUnit

/-! Actual scheme order of a nonzero stalk element is its finite
principal quotient length. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem schemeOrd_algebraMap_stalk_eq_length
    (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (x : C) (hx : coheight x = 1)
    (t : C.presheaf.stalk x) (ht : t ≠ 0) :
    C.ord (algebraMap (C.presheaf.stalk x) C.functionField t) x =
      ((Ring.ord (C.presheaf.stalk x) t).toNat : ℤ) := by
  letI : Ring.KrullDimLE 1 (C.presheaf.stalk x) :=
    krullDimLE_of_coheight_le hx.le
  have hnonzero : t ∈ nonZeroDivisors (C.presheaf.stalk x) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr ht
  have hfinite : Ring.ord (C.presheaf.stalk x) t ≠ ⊤ :=
    Ring.ord_ne_top hnonzero
  have hfield : algebraMap (C.presheaf.stalk x) C.functionField t ≠ 0 := by
    intro hz
    apply ht
    apply IsFractionRing.injective (C.presheaf.stalk x) C.functionField
    simpa using hz
  apply (C.ord_eq_iff hx hfield).2
  change Ring.ordFrac (C.presheaf.stalk x)
    (algebraMap (C.presheaf.stalk x) C.functionField t) =
      Multiplicative.ofAdd ((Ring.ord (C.presheaf.stalk x) t).toNat : ℤ)
  rw [Ring.ordFrac_eq_ord (C.presheaf.stalk x) ht]
  exact Ring.ordMonoidWithZeroHom_eq_coe (C.presheaf.stalk x) hnonzero
    (ENat.natCast_toNat hfinite).symm

end Negativity
