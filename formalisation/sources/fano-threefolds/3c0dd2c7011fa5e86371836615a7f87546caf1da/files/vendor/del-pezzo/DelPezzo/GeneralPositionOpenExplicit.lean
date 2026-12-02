import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Polynomial
open scoped Polynomial BigOperators

universe u

namespace DelPezzo.PlaneConfiguration.Explicit

variable {k : Type u} [Field k]

/-- Interpolation with the penultimate coefficient missing. Repeated roots in
the supplied multiset count with their actual polynomial multiplicities. -/
theorem eq_zero_of_missing_coefficient (q : k[X]) (s : Multiset k)
    (hc : 0 < s.card) (hs : s.sum ≠ 0) (hd : q.natDegree ≤ s.card)
    (hm : q.coeff (s.card - 1) = 0) (hr : q ≠ 0 → s ≤ q.roots) : q = 0 := by
  classical
  by_contra hq
  let P : k[X] := (s.map fun a => (Polynomial.X : k[X]) - Polynomial.C a).prod
  have hP : P.Monic := monic_multisetProd_X_sub_C s
  have hn : P.natDegree = s.card := natDegree_multiset_prod_X_sub_C_eq_card s
  have hfactor : q = P * C q.leadingCoeff :=
    eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hP
      ((s.prod_X_sub_C_dvd_iff_le_roots hq).2 (hr hq)) (hd.trans_eq hn.symm)
  have hcP : P.coeff (s.card - 1) = -s.sum := by
    have h := multiset_prod_X_sub_C_nextCoeff s
    change P.nextCoeff = -s.sum at h
    rw [nextCoeff_of_natDegree_pos (hn ▸ hc), hn] at h
    exact h
  have hcoeff := congrArg (fun p : k[X] => p.coeff (s.card - 1)) hfactor
  change q.coeff _ = (P * C q.leadingCoeff).coeff _ at hcoeff
  rw [hm, coeff_mul_C, hcP] at hcoeff
  exact (mul_ne_zero (neg_ne_zero.mpr hs) (leadingCoeff_ne_zero.mpr hq)) hcoeff.symm

/-- The extra copy of a marked point is an actual second root when the
polynomial and its first derivative both vanish there. -/
theorem roots_include_double (q : k[X]) (hq : q ≠ 0) (S : Finset k)
    (x : k) (hx : x ∈ S) (hv : ∀ y ∈ S, q.eval y = 0)
    (hj : q.derivative.eval x = 0) : x ::ₘ S.val ≤ q.roots := by
  classical
  have hbase : S.val ≤ q.roots := Finset.val_le_iff_val_subset.mpr fun y hy =>
    (q.mem_roots hq).2 (hv y hy)
  have htwo : 1 < q.rootMultiplicity x := by
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hq
    · intro n hn
      interval_cases n
      · simpa [Polynomial.IsRoot] using hv x hx
      · simpa [Polynomial.IsRoot] using hj
    · simp
  apply Multiset.le_iff_count.2
  intro y
  by_cases hy : y = x
  · subst y
    rw [Multiset.count_cons_self, Multiset.count_eq_one_of_mem S.nodup hx, count_roots]
    exact htwo
  · simpa [Multiset.count_cons, hy, Ne.symm hy] using (Multiset.le_iff_count.1 hbase y)

variable (k) [CharZero k]

/-- The eight selected affine x-coordinates are 1 through 8. -/
def parameter : Fin 8 ↪ k where
  toFun i := ((i.val + 1 : ℕ) : k)
  inj' := by
    intro i j h
    change ((i.val + 1 : ℕ) : k) = ((j.val + 1 : ℕ) : k) at h
    have hn : i.val + 1 = j.val + 1 := by exact_mod_cast h
    exact Fin.ext (Nat.add_right_cancel hn)

def parameters {n : ℕ} (e : Fin n ↪ Fin 8) : Finset k :=
  Finset.univ.map (e.trans (parameter k))

theorem selected_sum {n : ℕ} (e : Fin n ↪ Fin 8) :
    (parameters k e).val.sum = ((∑ i, ((e i).val + 1) : ℕ) : k) := by
  rw [Nat.cast_sum]
  rfl

theorem selected_sum_ne_zero {n : ℕ} (hn : 0 < n) (e : Fin n ↪ Fin 8) :
    (parameters k e).val.sum ≠ 0 := by
  rw [selected_sum, Nat.cast_ne_zero]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (Finset.sum_pos (fun i _ => Nat.zero_lt_succ (e i).val) Finset.univ_nonempty).ne'

/-- All triples and sextuples use this one interpolation certificate, with
univariate degrees three and six respectively. -/
theorem zero_at_parameters {n : ℕ} (hn : 0 < n) (e : Fin n ↪ Fin 8) (q : k[X])
    (hd : q.natDegree ≤ n) (hm : q.coeff (n - 1) = 0)
    (hv : ∀ i, q.eval (parameter k (e i)) = 0) : q = 0 := by
  let S := parameters k e
  have hc : S.val.card = n := by simp [S, parameters]
  apply eq_zero_of_missing_coefficient q S.val (hc ▸ hn) (selected_sum_ne_zero k hn e)
    (hd.trans_eq hc.symm) (hc ▸ hm)
  intro hq
  apply Finset.val_le_iff_val_subset.mpr
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (show x ∈ S from hx)
  exact (q.mem_roots hq).2 (hv i)

/-- The degree-nine restriction of a cubic has no degree-eight coefficient.
All eight values and the derivative at one of them determine this restriction. -/
theorem zero_at_eight_and_derivative (j : Fin 8) (q : k[X])
    (hd : q.natDegree ≤ 9) (hm : q.coeff 8 = 0)
    (hv : ∀ i, q.eval (parameter k i) = 0)
    (hj : q.derivative.eval (parameter k j) = 0) : q = 0 := by
  classical
  let e : Fin 8 ↪ Fin 8 := Function.Embedding.refl _
  let S := parameters k e
  let x := parameter k j
  have hc : (x ::ₘ S.val).card = 9 := by simp [S, parameters]
  have hx : x ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hs : (x ::ₘ S.val).sum ≠ 0 := by
    rw [Multiset.sum_cons, show S.val.sum = _ from selected_sum k e]
    change ((j.val + 1 : ℕ) : k) + ((∑ i, ((e i).val + 1) : ℕ) : k) ≠ 0
    rw [← Nat.cast_add, Nat.cast_ne_zero]
    omega
  apply eq_zero_of_missing_coefficient q (x ::ₘ S.val) (by omega) hs
    (hd.trans_eq hc.symm) (hc ▸ hm)
  intro hq
  apply roots_include_double q hq S x hx _ hj
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
  exact hv i


/-- The three line coefficients are determined by the chosen triple. -/
theorem line_values (e : Fin 3 ↪ Fin 8) (c : Fin 3 → k)
    (h : ∀ i, c 0 + c 1 * (parameter k (e i)) ^ 1 + c 2 * (parameter k (e i)) ^ 3 = 0) : c = 0 := by
  let q : k[X] := C (c 0) + C (c 1) * (Polynomial.X : k[X]) ^ 1 + C (c 2) * (Polynomial.X : k[X]) ^ 3
  have hq : q = 0 := by
    apply zero_at_parameters k (n := 3) (by decide) e
    · have b0 : (Polynomial.C (c 0)).natDegree ≤ 3 :=
        (Polynomial.natDegree_C (c 0)).le.trans (Nat.zero_le 3)
      have b1 := Polynomial.natDegree_add_le_of_degree_le b0
        ((Polynomial.natDegree_C_mul_X_pow_le (c 1) 1).trans (show 1 ≤ 3 by decide))
      have b2 := Polynomial.natDegree_add_le_of_degree_le b1
        ((Polynomial.natDegree_C_mul_X_pow_le (c 2) 3).trans (show 3 ≤ 3 by decide))
      exact b2
    · norm_num [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    · intro i
      simpa [q] using h i
  have h0 : c 0 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 0) hq
  have h1 : c 1 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 1) hq
  have h3 : c 2 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 3) hq
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h3

/-- The six conic coefficients are determined by the chosen sextuple. -/
theorem conic_values (e : Fin 6 ↪ Fin 8) (c : Fin 6 → k)
    (h : ∀ i, c 0 + c 1 * (parameter k (e i)) ^ 1 + c 2 * (parameter k (e i)) ^ 2 + c 3 * (parameter k (e i)) ^ 3 + c 4 * (parameter k (e i)) ^ 4 + c 5 * (parameter k (e i)) ^ 6 = 0) : c = 0 := by
  let q : k[X] := C (c 0) + C (c 1) * (Polynomial.X : k[X]) ^ 1 + C (c 2) * (Polynomial.X : k[X]) ^ 2 + C (c 3) * (Polynomial.X : k[X]) ^ 3 + C (c 4) * (Polynomial.X : k[X]) ^ 4 + C (c 5) * (Polynomial.X : k[X]) ^ 6
  have hq : q = 0 := by
    apply zero_at_parameters k (n := 6) (by decide) e
    · have b0 : (Polynomial.C (c 0)).natDegree ≤ 6 :=
        (Polynomial.natDegree_C (c 0)).le.trans (Nat.zero_le 6)
      have b1 := Polynomial.natDegree_add_le_of_degree_le b0
        ((Polynomial.natDegree_C_mul_X_pow_le (c 1) 1).trans (show 1 ≤ 6 by decide))
      have b2 := Polynomial.natDegree_add_le_of_degree_le b1
        ((Polynomial.natDegree_C_mul_X_pow_le (c 2) 2).trans (show 2 ≤ 6 by decide))
      have b3 := Polynomial.natDegree_add_le_of_degree_le b2
        ((Polynomial.natDegree_C_mul_X_pow_le (c 3) 3).trans (show 3 ≤ 6 by decide))
      have b4 := Polynomial.natDegree_add_le_of_degree_le b3
        ((Polynomial.natDegree_C_mul_X_pow_le (c 4) 4).trans (show 4 ≤ 6 by decide))
      have b5 := Polynomial.natDegree_add_le_of_degree_le b4
        ((Polynomial.natDegree_C_mul_X_pow_le (c 5) 6).trans (show 6 ≤ 6 by decide))
      exact b5
    · norm_num [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    · intro i
      simpa [q] using h i
  have h0 : c 0 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 0) hq
  have h1 : c 1 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 1) hq
  have h2 : c 2 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 2) hq
  have h3 : c 3 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 3) hq
  have h4 : c 4 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 4) hq
  have h6 : c 5 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 6) hq
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h6

set_option maxHeartbeats 650000 in
/-- The cubic coefficient vector is determined by eight values and both affine partials. -/
theorem cubic_values_and_jet (j : Fin 8) (c : Fin 10 → k)
    (h : ∀ i, c 0 + c 1 * (parameter k i) ^ 1 + c 2 * (parameter k i) ^ 2 + c 3 * (parameter k i) ^ 3 + c 4 * (parameter k i) ^ 3 + c 5 * (parameter k i) ^ 4 + c 6 * (parameter k i) ^ 5 + c 7 * (parameter k i) ^ 6 + c 8 * (parameter k i) ^ 7 + c 9 * (parameter k i) ^ 9 = 0)
    (hx : c 1 + 2*c 2*(parameter k j) + 3*c 3*(parameter k j)^2 + c 5*(parameter k j)^3 + 2*c 6*(parameter k j)^4 + c 8*(parameter k j)^6 = 0)
    (hy : c 4 + c 5*(parameter k j) + c 6*(parameter k j)^2 + 2*c 7*(parameter k j)^3 + 2*c 8*(parameter k j)^4 + 3*c 9*(parameter k j)^6 = 0) : c = 0 := by
  let q : k[X] := C (c 0) + C (c 1) * (Polynomial.X : k[X]) ^ 1 + C (c 2) * (Polynomial.X : k[X]) ^ 2 + C (c 3) * (Polynomial.X : k[X]) ^ 3 + C (c 4) * (Polynomial.X : k[X]) ^ 3 + C (c 5) * (Polynomial.X : k[X]) ^ 4 + C (c 6) * (Polynomial.X : k[X]) ^ 5 + C (c 7) * (Polynomial.X : k[X]) ^ 6 + C (c 8) * (Polynomial.X : k[X]) ^ 7 + C (c 9) * (Polynomial.X : k[X]) ^ 9
  have hq : q = 0 := by
    apply zero_at_eight_and_derivative k j
    · have b0 : (Polynomial.C (c 0)).natDegree ≤ 9 :=
        (Polynomial.natDegree_C (c 0)).le.trans (Nat.zero_le 9)
      have b1 := Polynomial.natDegree_add_le_of_degree_le b0
        ((Polynomial.natDegree_C_mul_X_pow_le (c 1) 1).trans (show 1 ≤ 9 by decide))
      have b2 := Polynomial.natDegree_add_le_of_degree_le b1
        ((Polynomial.natDegree_C_mul_X_pow_le (c 2) 2).trans (show 2 ≤ 9 by decide))
      have b3 := Polynomial.natDegree_add_le_of_degree_le b2
        ((Polynomial.natDegree_C_mul_X_pow_le (c 3) 3).trans (show 3 ≤ 9 by decide))
      have b4 := Polynomial.natDegree_add_le_of_degree_le b3
        ((Polynomial.natDegree_C_mul_X_pow_le (c 4) 3).trans (show 3 ≤ 9 by decide))
      have b5 := Polynomial.natDegree_add_le_of_degree_le b4
        ((Polynomial.natDegree_C_mul_X_pow_le (c 5) 4).trans (show 4 ≤ 9 by decide))
      have b6 := Polynomial.natDegree_add_le_of_degree_le b5
        ((Polynomial.natDegree_C_mul_X_pow_le (c 6) 5).trans (show 5 ≤ 9 by decide))
      have b7 := Polynomial.natDegree_add_le_of_degree_le b6
        ((Polynomial.natDegree_C_mul_X_pow_le (c 7) 6).trans (show 6 ≤ 9 by decide))
      have b8 := Polynomial.natDegree_add_le_of_degree_le b7
        ((Polynomial.natDegree_C_mul_X_pow_le (c 8) 7).trans (show 7 ≤ 9 by decide))
      have b9 := Polynomial.natDegree_add_le_of_degree_le b8
        ((Polynomial.natDegree_C_mul_X_pow_le (c 9) 9).trans (show 9 ≤ 9 by decide))
      exact b9
    · norm_num [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    · intro i
      simpa [q] using h i
    · simp only [q, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul_X_pow,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
        Polynomial.eval_pow, Polynomial.eval_X]
      norm_num
      linear_combination hx + 3*(parameter k j)^2*hy
  have h0 : c 0 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 0) hq
  have h1 : c 1 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 1) hq
  have h2 : c 2 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 2) hq
  have h3 : c 3 + c 4 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 3) hq
  have h4 : c 5 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 4) hq
  have h5 : c 6 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 5) hq
  have h6 : c 7 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 6) hq
  have h7 : c 8 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 7) hq
  have h9 : c 9 = 0 := by
    simpa [q, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] using congrArg (fun p : k[X] => p.coeff 9) hq
  have hfour : c 4 = 0 := by simpa [h4, h5, h6, h7, h9] using hy
  have hthree : c 3 = 0 := by simpa [hfour] using h3
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h4 | exact h5 | exact h6 | exact h7 | exact h9 | exact hthree | exact hfour

end DelPezzo.PlaneConfiguration.Explicit
