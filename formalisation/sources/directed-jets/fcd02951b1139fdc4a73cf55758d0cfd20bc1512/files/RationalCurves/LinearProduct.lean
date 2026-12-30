import RationalCurves.FirstCoefficient
import RationalCurves.LinearTaylor

/-! When setting the parameters to zero gives a constant series,
only the two endpoints in each convolution can contribute to its
first variation. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 500000

variable {σ D : Type*} [CommRing D] {n : ℕ}

def Specializes (x : Trunc (MvPolynomial σ D) n) (c : D) : Prop :=
  ∀ j, constantCoeff (term x j) = if j.val = 0 then c else 0

theorem Specializes.cut {x : Trunc (MvPolynomial σ D) n} {c : D}
    (h : Specializes x c) {k : ℕ} (e : k ≤ n) : Specializes (Jets.cut e x) c := by
  intro j
  rw [term_cut,h]
  rfl

theorem Specializes.speed {x : Trunc (MvPolynomial σ D) (n+1)} {c : D}
    (h : Specializes x c) : Specializes (Jets.speed x) 0 := by
  intro j
  rw [term_speed,map_mul,h]
  simp

theorem linear_product (i : σ) {x y : Trunc (MvPolynomial σ D) n} {c d : D}
    (hx : Specializes x c) (hy : Specializes y d) (j : Fin n) :
    linearAt i (term (x*y) j) =
      c * linearAt i (term y j) + d * linearAt i (term x j) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Specializes (reduce n p) c at hx
  change Specializes (reduce n q) d at hy
  change linearAt i (term (reduce n p * reduce n q) j) =
    c * linearAt i (term (reduce n q) j) + d * linearAt i (term (reduce n p) j)
  have hz (a : ℕ) (ha : a < n) :
      constantCoeff (p.coeff a) = if a = 0 then c else 0 := by
    rw [← show term (reduce n p) ⟨a,ha⟩ = p.coeff a from term_reduce _ _]
    exact hx _
  have ht (a : ℕ) (ha : a < n) :
      constantCoeff (q.coeff a) = if a = 0 then d else 0 := by
    rw [← show term (reduce n q) ⟨a,ha⟩ = q.coeff a from term_reduce _ _]
    exact hy _
  rw [← map_mul,term_reduce,term_reduce,term_reduce,Polynomial.coeff_mul,map_sum]
  simp only [linearAt_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (0,j.val)]
    · simp [hz _ (Nat.zero_lt_of_lt j.isLt)]
    · rintro ⟨a,b⟩ hab hne
      have ha : a + b = j.val := Finset.mem_antidiagonal.mp hab
      change (a,b) ≠ (0,j.val) at hne
      simp only [ne_eq,Prod.mk.injEq] at hne
      dsimp only
      rw [hz a (by omega),if_neg (by omega),zero_mul]
    · simp
  · rw [Finset.sum_eq_single (j.val,0)]
    · simp [ht _ (Nat.zero_lt_of_lt j.isLt)]
    · rintro ⟨a,b⟩ hab hne
      have ha : a + b = j.val := Finset.mem_antidiagonal.mp hab
      change (a,b) ≠ (j.val,0) at hne
      simp only [ne_eq,Prod.mk.injEq] at hne
      dsimp only
      rw [ht b (by omega),if_neg (by omega),zero_mul]
    · simp

end
end RationalCurves.Jets
