import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Truncation at the marked point

Version 13, lines 216–231. Work over an arbitrary commutative base ring R,
so these identities also apply to families and to positive characteristic.
At precision n the retained coefficients are 0 through n-1.
-/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {R I : Type*} [CommRing R] {k n : ℕ}

abbrev Trunc (R : Type*) [CommRing R] (n : ℕ) :=
  R[X] ⧸ Ideal.span {(X : R[X]) ^ n}

def reduce (n : ℕ) : R[X] →+* Trunc R n :=
  Ideal.Quotient.mk _

theorem reduce_eq_iff {p q : R[X]} :
    reduce n p = reduce n q ↔ X ^ n ∣ p - q := by
  rw [reduce, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem reduce_zero_iff {p : R[X]} :
    reduce n p = 0 ↔ X ^ n ∣ p := by
  rw [← map_zero (reduce n), reduce_eq_iff, sub_zero]

theorem agree_iff {p q : R[X]} :
    reduce n p = reduce n q ↔ ∀ i < n, p.coeff i = q.coeff i := by
  simp only [reduce_eq_iff, X_pow_dvd_iff, coeff_sub, sub_eq_zero]

theorem weaken {p q : R[X]} (h : reduce n p = reduce n q) (le : k ≤ n) :
    reduce k p = reduce k q :=
  agree_iff.mpr fun i hi => agree_iff.mp h i (lt_of_lt_of_le hi le)

/-- Differentiation is well defined with one fewer retained coefficient. -/
theorem velocity_congr {p q : R[X]} (h : reduce (k+1) p = reduce (k+1) q) :
    reduce k (derivative p) = reduce k (derivative q) := by
  apply agree_iff.mpr
  intro i hi
  rw [coeff_derivative, coeff_derivative, agree_iff.mp h _ (Nat.succ_lt_succ hi)]

def truncate (n : ℕ) (b : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range n, monomial i (b i)

theorem coeff_truncate (b : ℕ → R) (i : ℕ) :
    (truncate n b).coeff i = if i < n then b i else 0 := by
  simp [truncate, coeff_monomial]

theorem truncate_bound (b : ℕ → R) : (truncate (k+1) b).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_truncate, if_neg (by omega)]

theorem eq_of_low_degree {p q : R[X]} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    (h : reduce (k+1) p = reduce (k+1) q) : p = q := by
  ext i
  by_cases hi : i < k+1
  · exact agree_iff.mp h i hi
  · rw [coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]

/-- Every residue has a unique degree-at-most-k polynomial representative. -/
theorem existsUnique_rep (p : Trunc R (k+1)) :
    ∃! q : R[X], q.natDegree ≤ k ∧ reduce (k+1) q = p := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
  have h : reduce (k+1) (truncate (k+1) q.coeff) = reduce (k+1) q := by
    exact agree_iff.mpr fun i hi => by rw [coeff_truncate, if_pos hi]
  exact ⟨_, ⟨truncate_bound _, h⟩, fun r hr => eq_of_low_degree hr.1 (truncate_bound _)
    (hr.2.trans h.symm)⟩

/-- Substitution in a polynomial commutes with passing to the truncated ring. -/
theorem eval_congr {P Q : I → R[X]} (h : ∀ i, reduce n (P i) = reduce n (Q i))
    (G : MvPolynomial I R) :
    reduce n (MvPolynomial.eval₂Hom C P G) = reduce n (MvPolynomial.eval₂Hom C Q G) := by
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom, funext h]

/-- In a trivialisation of the line at x, the centre is the actual constant
coefficient, and the remaining k coefficients are the jet coordinates. -/
@[ext] structure Based (s : I → R) (k : ℕ) where
  poly : I → R[X]
  centre : ∀ i, (poly i).coeff 0 = s i
  bound : ∀ i, (poly i).natDegree ≤ k

def blockEquiv (s : I → R) (k : ℕ) : Based s k ≃ (Fin k → I → R) where
  toFun P j i := (P.poly i).coeff (j.val+1)
  invFun B :=
    { poly := fun i => truncate (k+1) (fun
        | 0 => s i
        | j+1 => if h : j < k then B ⟨j,h⟩ i else 0)
      centre := fun i => by simp [coeff_truncate]
      bound := fun i => truncate_bound _ }
  left_inv P := by
    apply Based.ext
    funext i
    apply eq_of_low_degree (truncate_bound _) (P.bound i)
    apply agree_iff.mpr
    intro n hn
    simp only [coeff_truncate, if_pos hn]
    cases n with
    | zero => exact (P.centre i).symm
    | succ j => simp [show j < k by omega]
  right_inv B := by
    funext j i
    simp [coeff_truncate, j.isLt]

end
end RationalCurves.Jets
