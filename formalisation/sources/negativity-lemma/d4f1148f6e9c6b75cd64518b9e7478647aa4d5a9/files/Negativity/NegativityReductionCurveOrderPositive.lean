import Negativity.NegativityReductionOrderAtCenter
import Mathlib.RingTheory.Length

/-! At a codimension-one point of an arbitrary integral locally Noetherian
curve, a nonzero nonunit regular germ has strictly positive order. This uses
the genuine quotient-module length definition and does not assume normality. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem scheme_ord_pos_of_nonzero_nonunit_stalk_element
    (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (c : C) (hc : coheight c = 1)
    (a : C.presheaf.stalk c) (ha : a ≠ 0) (hnotunit : ¬ IsUnit a) :
    0 < C.ord (algebraMap (C.presheaf.stalk c) C.functionField a) c := by
  let R := C.presheaf.stalk c
  letI : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hc.le
  haveI : Nontrivial (R ⧸ Ideal.span {a}) :=
    Submodule.Quotient.nontrivial_iff.mpr
      (by intro htop; exact hnotunit (Ideal.span_singleton_eq_top.mp htop))
  have hlenpos : 0 < Ring.ord R a := by
    change 0 < Module.length R (R ⧸ Ideal.span {a})
    exact Module.length_pos
  have hfinite : Ring.ord R a ≠ ⊤ :=
    Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hnpos : (0 : ℤ) < n := by
    rw [← hn] at hlenpos
    exact_mod_cast hlenpos
  have hmap0 : algebraMap R C.functionField a ≠ 0 := by
    intro hz
    exact ha ((IsFractionRing.injective R C.functionField) (by simpa using hz))
  have horder : C.ord (algebraMap R C.functionField a) c = (n : ℤ) := by
    rw [C.ord_eq_iff hc hmap0]
    change Ring.ordFrac R (algebraMap R C.functionField a) =
      Multiplicative.ofAdd (n : ℤ)
    rw [Ring.ordFrac_eq_ord R ha]
    exact Ring.ordMonoidWithZeroHom_eq_coe R
      (mem_nonZeroDivisors_iff_ne_zero.mpr ha) hn.symm
  rw [horder]
  exact hnpos

end Negativity
