import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

open MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusNine.Boundary

variable {k : Type u} [Field k]

private def Omits (i : Fin 6) (p : MvPolynomial (Fin 6) k) : Prop := i ∉ p.vars

private lemma omitsX {i j : Fin 6} (h : i ≠ j) : Omits i (X (R := k) j) := by
  simpa [Omits, vars_X] using h

private lemma omitsC (i : Fin 6) (a : k) : Omits i (C a) := by simp [Omits]

private lemma omitsPow {i} {p : MvPolynomial (Fin 6) k} (a : Omits i p) (n : ℕ) :
    Omits i (p ^ n) := fun h => a (vars_pow p n h)

private lemma omitsNeg {i} {p : MvPolynomial (Fin 6) k} (a : Omits i p) :
    Omits i (-p) := by simpa only [Omits, vars_neg] using a

private lemma omitsMul {i} {p q : MvPolynomial (Fin 6) k} (a : Omits i p) (b : Omits i q) :
    Omits i (p * q) := fun h => (Finset.mem_union.mp (vars_mul p q h)).elim a b

private lemma omitsAdd {i} {p q : MvPolynomial (Fin 6) k} (a : Omits i p) (b : Omits i q) :
    Omits i (p + q) := fun h => (Finset.mem_union.mp (vars_add_subset p q h)).elim a b

private lemma omitsSub {i} {p q : MvPolynomial (Fin 6) k} (a : Omits i p) (b : Omits i q) :
    Omits i (p - q) := fun h => (Finset.mem_union.mp (vars_sub_subset p (q := q) h)).elim a b

noncomputable def symTwo (k : Type u) [Field k] (a b v : Fin 6) : MvPolynomial (Fin 6) k :=
  X a * X b - X v ^ 2

/-- A principal two-by-two minor of the generic symmetric matrix is
irreducible, including in the polynomial ring with its unused variables. -/
theorem irreducible_symTwo (a b v : Fin 6) (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) :
    Irreducible (symTwo k a b v) := by
  classical
  unfold symTwo
  rw [sub_eq_add_neg]
  apply irreducible_mul_X_add
  · exact X_ne_zero a
  · exact omitsX hab.symm
  · exact omitsNeg (omitsPow (omitsX hbv) 2)
  · apply (X_prime (R := k) (i := a)).irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    let z : Fin 6 → k := fun j => if j = v then 1 else 0
    have d := (eval z).map_dvd h
    simpa [z, hav] using d

noncomputable def cubicRemainder (k : Type u) [Field k] : MvPolynomial (Fin 6) k :=
  C (2 : k) * X 1 * X 2 * X 4 - X 3 * X 2 ^ 2 - X 0 * X 4 ^ 2

noncomputable def symThree (k : Type u) [Field k] : MvPolynomial (Fin 6) k :=
  symTwo k 0 3 1 * X 5 + cubicRemainder k

/-- Irreducibility of the determinant of the generic symmetric
three-by-three matrix in upper-triangular row-major coordinates. -/
theorem irreducible_symThree : Irreducible (symThree k) := by
  classical
  have irr := irreducible_symTwo (k := k) 0 3 1 (by decide) (by decide) (by decide)
  apply irreducible_mul_X_add
  · exact irr.ne_zero
  · exact omitsSub (omitsMul (omitsX (by decide)) (omitsX (by decide))) (omitsPow (omitsX (by decide)) 2)
  · exact omitsSub (omitsSub
      (omitsMul (omitsMul (omitsMul (omitsC 5 (2 : k)) (omitsX (by decide))) (omitsX (by decide))) (omitsX (by decide)))
      (omitsMul (omitsX (by decide)) (omitsPow (omitsX (by decide)) 2)))
      (omitsMul (omitsX (by decide)) (omitsPow (omitsX (by decide)) 2))
  · apply irr.isRelPrime_iff_not_dvd.mpr
    intro h
    let z : Fin 6 → k := ![1, 0, 0, 0, 1, 0]
    have d := (eval z).map_dvd h
    simpa [z, symTwo, cubicRemainder] using d

end FanoThreefolds.PanelE.GenusNine.Boundary
