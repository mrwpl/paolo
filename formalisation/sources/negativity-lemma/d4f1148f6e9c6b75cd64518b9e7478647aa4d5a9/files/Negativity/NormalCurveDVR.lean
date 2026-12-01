import Negativity.RationalOrderLocus
import Mathlib.RingTheory.KrullDimension.Field

/-! Codimension-one stalks of a normal Noetherian integral curve are
discrete valuation rings, with the field case excluded by coheight one. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem normalCurve_stalk_isDVR
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (x : C) (hx : coheight x = 1) :
    IsDiscreteValuationRing (C.presheaf.stalk x) := by
  letI : IsIntegrallyClosed (C.presheaf.stalk x) := hnormal x
  have hnotfield : ¬ IsField (C.presheaf.stalk x) := by
    intro hfield
    have hdim := ringKrullDim_eq_zero_of_isField hfield
    rw [ringKrullDim_stalk_eq_coheight, hx] at hdim
    exact one_ne_zero hdim
  have hvaluation : ValuationRing (C.presheaf.stalk x) :=
    valuationRing_stalk_of_krullDim_one C hC x
  exact ((IsDiscreteValuationRing.TFAE (C.presheaf.stalk x) hnotfield).out 2 1).mp
    hvaluation

/-- At a codimension-one point where `h` is regular, strict positive order
is equivalent to noninvertibility of its actual regular germ. -/
theorem ord_pos_iff_not_isUnit_regularGerm
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField) (hh : h ≠ 0)
    (x : C) (hx : coheight x = 1)
    (hxU : x ∈ rationalRegularLocus C h) :
    0 < C.ord h x ↔
      ¬ IsUnit (C.presheaf.germ (rationalRegularLocus C h) x hxU
        (rationalRegularSection C h)) := by
  let U := rationalRegularLocus C h
  letI : Nonempty U := ⟨⟨x, hxU⟩⟩
  letI : IsDiscreteValuationRing (C.presheaf.stalk x) :=
    normalCurve_stalk_isDVR C hC hnormal x hx
  let g := C.presheaf.germ U x hxU (rationalRegularSection C h)
  have hval : C.germToFunctionField U (rationalRegularSection C h) = h :=
    rationalRegularSection_value C h
  have hunit : IsUnit g ↔ C.ord h x = 0 := by
    rw [C.ord_eq_iff hx hh]
    change IsUnit g ↔ Ring.ordFrac (C.presheaf.stalk x) h = 1
    rw [← hval, ← C.algebraMap_germ_eq_germToFunctionField hxU
      (rationalRegularSection C h)]
    exact Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing
  have hnonneg := ord_nonneg_of_mem_rationalRegularLocus C h hh x hxU
  constructor
  · intro hpos hG
    have hz := hunit.mp hG
    omega
  · intro hG
    have hne : C.ord h x ≠ 0 := by
      intro heq
      exact hG (hunit.mpr heq)
    omega

end Negativity
