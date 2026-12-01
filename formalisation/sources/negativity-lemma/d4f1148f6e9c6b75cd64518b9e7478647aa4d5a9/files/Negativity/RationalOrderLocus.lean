import Negativity.RationalMapGeometricFiberSum
import Negativity.LocalLengthOrder

/-! Sign information for the order of a rational function on its actual
regularity loci. -/

noncomputable section

open AlgebraicGeometry Order TopologicalSpace

namespace Negativity

universe u

theorem ord_nonneg_of_mem_rationalRegularLocus
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (h : C.functionField) (hh : h ≠ 0)
    (x : C) (hxU : x ∈ rationalRegularLocus C h) :
    0 ≤ C.ord h x := by
  by_cases hx : coheight x = 1
  · let U := rationalRegularLocus C h
    letI : Nonempty U := ⟨⟨x, hxU⟩⟩
    let a := rationalRegularSection C h
    have hval : C.germToFunctionField U a = h :=
      rationalRegularSection_value C h
    have ha : a ≠ 0 := by
      intro hz
      apply hh
      rw [← hval, hz, map_zero]
    obtain ⟨n, _, hn⟩ := scheme_ord_of_regular_eq_local_length C x hxU hx a ha
    rw [hval] at hn
    rw [hn]
    exact Int.natCast_nonneg n
  · rw [C.ord_eq_zero_of_coheight_neq_one hx]

theorem ord_inverse_eq_neg
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (h : C.functionField) (hh : h ≠ 0) (x : C) :
    C.ord h⁻¹ x = -C.ord h x := by
  have hmul := C.ord_mul hh (inv_ne_zero hh) (x := x)
  rw [mul_inv_cancel₀ hh] at hmul
  have hone : C.ord (1 : C.functionField) x = 0 := by
    letI : Nonempty (⊤ : C.Opens) := ⟨⟨x, trivial⟩⟩
    convert C.ord_of_isUnit (U := ⊤) (f := (1 : Γ(C, ⊤))) isUnit_one
      (Set.mem_univ x) using 1 <;> simp
  omega

theorem ord_nonpos_of_mem_inverseRegularLocus
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (h : C.functionField) (hh : h ≠ 0)
    (x : C) (hxV : x ∈ rationalRegularLocus C h⁻¹) :
    C.ord h x ≤ 0 := by
  have hinv := ord_nonneg_of_mem_rationalRegularLocus C h⁻¹ (inv_ne_zero hh) x hxV
  rw [ord_inverse_eq_neg C h hh x] at hinv
  omega

theorem ord_eq_zero_of_mem_both_rationalRegularLoci
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (h : C.functionField) (hh : h ≠ 0)
    (x : C)
    (hxU : x ∈ rationalRegularLocus C h)
    (hxV : x ∈ rationalRegularLocus C h⁻¹) :
    C.ord h x = 0 := by
  have hpos := ord_nonneg_of_mem_rationalRegularLocus C h hh x hxU
  have hinv := ord_nonpos_of_mem_inverseRegularLocus C h hh x hxV
  omega

theorem mem_rationalRegularLocus_of_ord_pos
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField) (hh : h ≠ 0)
    (x : C) (hx : 0 < C.ord h x) :
    x ∈ rationalRegularLocus C h := by
  have hcover := rationalRegularLocus_sup_inv_eq_top C hC hnormal h
  have hmem : x ∈ rationalRegularLocus C h ⊔ rationalRegularLocus C h⁻¹ := by
    rw [hcover]
    trivial
  rcases Opens.mem_sup.mp hmem with hU | hV
  · exact hU
  · have hnonpos := ord_nonpos_of_mem_inverseRegularLocus C h hh x hV
    omega

theorem mem_inverseRegularLocus_of_ord_neg
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField) (hh : h ≠ 0)
    (x : C) (hx : C.ord h x < 0) :
    x ∈ rationalRegularLocus C h⁻¹ := by
  have hcover := rationalRegularLocus_sup_inv_eq_top C hC hnormal h
  have hmem : x ∈ rationalRegularLocus C h ⊔ rationalRegularLocus C h⁻¹ := by
    rw [hcover]
    trivial
  rcases Opens.mem_sup.mp hmem with hU | hV
  · have hnonneg := ord_nonneg_of_mem_rationalRegularLocus C h hh x hU
    omega
  · exact hV

end Negativity
