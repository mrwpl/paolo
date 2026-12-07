import MMP.AlgebraicGeometry.Divisor.Arithmetic
import MMP.AlgebraicGeometry.MMP.Steps
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CartierPart
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import StacksFrontier.AlgebraicGeometry.Chow.DenominatorQuotients.ComponentOrder

open AlgebraicGeometry
open MMP.Flips (maximalIdealOrder maximalIdealOrder_mul maximalIdealOrder_spec)
open IsLocalRing (maximalIdeal)

universe u

namespace DelPezzo.BlowupCriterion

section LocalRing

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

private theorem mem_pow_iff_le_order {f : R} (hf : f ≠ 0) (t : ℕ) :
    f ∈ maximalIdeal R ^ t ↔ t ≤ maximalIdealOrder R f := by
  obtain ⟨hmem, hnot⟩ := maximalIdealOrder_spec hf
  constructor
  · intro h
    by_contra! hlt
    exact hnot (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) h)
  · exact fun h => Ideal.pow_le_pow_right h hmem

private theorem order_one (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    maximalIdealOrder R 1 = 0 := by
  have h := maximalIdealOrder_mul (one_ne_zero : (1 : R) ≠ 0) (one_ne_zero : (1 : R) ≠ 0)
  rw [one_mul] at h
  omega

private theorem order_pow {f : R} (hf : f ≠ 0) (n : ℕ) :
    maximalIdealOrder R (f ^ n) = n * maximalIdealOrder R f := by
  letI := IsRegularLocalRing.isDomain R
  induction n with
  | zero => rw [pow_zero, order_one, Nat.zero_mul]
  | succ n ih =>
    rw [pow_succ, maximalIdealOrder_mul (pow_ne_zero n hf) hf, ih, Nat.succ_mul]

private theorem order_product {ι : Type*} (T : Finset ι) (g : ι → R)
    (hg : ∀ i, g i ≠ 0) :
    maximalIdealOrder R (∏ i ∈ T, g i) = ∑ i ∈ T, maximalIdealOrder R (g i) := by
  classical
  letI := IsRegularLocalRing.isDomain R
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, order_one]
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      maximalIdealOrder_mul (hg i) (Finset.prod_ne_zero_iff.mpr fun j _ => hg j), ih]

end LocalRing

private theorem primeMultiplicity_eq_order {X : Scheme.{u}} (C : MMP.Mori.PrimeDivisor X)
    (p : X) [IsRegularLocalRing (X.presheaf.stalk p)] (g : X.presheaf.stalk p)
    (hg : C.idealSheaf.stalkIdeal p = Ideal.span {g}) (hn : g ≠ 0) :
    (C.multiplicityAt p).toNat = maximalIdealOrder (X.presheaf.stalk p) g := by
  have he : C.multiplicityAt p = (maximalIdealOrder (X.presheaf.stalk p) g : ℕ∞) := by
    rw [C.multiplicityAt_eq_localMultiplicity hg]
    apply le_antisymm
    · exact iSup₂_le fun t ht => ENat.natCast_le_natCast.mpr ((mem_pow_iff_le_order hn t).mp ht)
    · exact MMP.Mori.le_localMultiplicity ((mem_pow_iff_le_order hn _).2 le_rfl)
  exact congrArg ENat.toNat he

/-- At a regular point the order of a finite product of integral Cartier
divisors counts all factors, including repetitions. -/
theorem stalk_primeProduct_le_pow_iff {X : Scheme.{u}} [IsIntegral X]
    (a : MMP.Mori.PrimeDivisor X →₀ ℕ)
    (hC : ∀ C : MMP.Mori.PrimeDivisor X, Stacks.Divisors.IsEffectiveCartierDivisor C.idealSheaf)
    (p : X) (hr : IsRegularLocalRing (X.presheaf.stalk p)) (t : ℕ) :
    (a.prod (fun C n => C.idealSheaf ^ n)).stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ t ↔
      t ≤ a.sum (fun C n => n * (C.multiplicityAt p).toNat) := by
  classical
  let R := X.presheaf.stalk p
  letI : IsRegularLocalRing R := hr
  letI : IsDomain R := IsRegularLocalRing.isDomain R
  obtain ⟨g, hg⟩ : ∃ g : MMP.Mori.PrimeDivisor X → R,
      ∀ C, IdealSheafData.stalk C.idealSheaf p = Ideal.span {g C} ∧ g C ≠ 0 := by
    have h (C : MMP.Mori.PrimeDivisor X) : ∃ f : R,
        IdealSheafData.stalk C.idealSheaf p = Ideal.span {f} ∧ f ≠ 0 := by
      obtain ⟨f, he, hf⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor (hC C) p
      exact ⟨f, he, nonZeroDivisors.ne_zero hf⟩
    exact ⟨fun C => (h C).choose, fun C => (h C).choose_spec⟩
  let f := ∏ C ∈ a.support, g C ^ a C
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun C _ => pow_ne_zero _ (hg C).2
  have hspan : (a.prod (fun C n => C.idealSheaf ^ n)).stalkIdeal p = Ideal.span {f} := by
    rw [Scheme.IdealSheafData.stalkIdeal_eq_stalk]
    change IdealSheafData.stalk (∏ C ∈ a.support, C.idealSheaf ^ a C) p = Ideal.span {f}
    rw [stalk_finset_product (fun C : MMP.Mori.PrimeDivisor X => C.idealSheaf) a a.support p]
    refine (Finset.prod_congr rfl (fun C _ => ?_)).trans
      (Ideal.prod_span_singleton a.support (fun C => g C ^ a C))
    rw [(hg C).1, Ideal.span_singleton_pow]
  have horder : maximalIdealOrder R f = a.sum (fun C n => n * (C.multiplicityAt p).toNat) := by
    refine (order_product a.support (fun C => g C ^ a C) (fun C => pow_ne_zero _ (hg C).2)).trans
      (Finset.sum_congr rfl (fun C _ => ?_))
    change maximalIdealOrder R (g C ^ a C) = a C * (C.multiplicityAt p).toNat
    rw [order_pow (hg C).2, primeMultiplicity_eq_order C p (g C)
      ((Scheme.IdealSheafData.stalkIdeal_eq_stalk _ _).trans (hg C).1) (hg C).2]
  rw [hspan, Ideal.span_singleton_le_iff_mem, mem_pow_iff_le_order hf t, horder]

end DelPezzo.BlowupCriterion
