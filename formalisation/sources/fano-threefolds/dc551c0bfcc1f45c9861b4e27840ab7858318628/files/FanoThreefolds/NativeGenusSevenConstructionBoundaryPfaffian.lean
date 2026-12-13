import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.CommRing

open MvPolynomial
namespace FanoThreefolds.PanelE.GenusSeven.Spinor

noncomputable def fourPfaffian {k : Type*} [Field k] (s : Fin 6 ↪ Fin 10) : MvPolynomial (Fin 10) k :=
  X (s 0)*X (s 1) - X (s 2)*X (s 3) + X (s 4)*X (s 5)

private theorem notMem_product_vars {k : Type*} [Field k] {i a b : Fin 10}
    (ha : i ≠ a) (hb : i ≠ b) :
    i ∉ ((X a : MvPolynomial (Fin 10) k) * X b).vars := by
  intro hx
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul (X a : MvPolynomial (Fin 10) k) (X b) hx) with h | h
  · exact ha (by simpa only [vars_X,Finset.mem_singleton] using h)
  · exact hb (by simpa only [vars_X,Finset.mem_singleton] using h)

/-- Setting the last two variables to one and the others to zero detects the
constant term as nondivisible by the leading coefficient. -/
private theorem pfaffian_relativePrime {k : Type*} [Field k] (s : Fin 6 ↪ Fin 10) :
    IsRelPrime (X (s 0) : MvPolynomial (Fin 10) k) (X (s 4)*X (s 5) - X (s 2)*X (s 3)) := by
  classical
  let c (j : Fin 10) : k := if j = s 4 ∨ j = s 5 then 1 else 0
  let ev : MvPolynomial (Fin 10) k →+* k := MvPolynomial.eval c
  have evX (i : Fin 6) : ev (X (s i)) = if i = 4 ∨ i = 5 then 1 else 0 := by
    change MvPolynomial.eval c (X (s i)) = _
    rw [MvPolynomial.eval_X]
    simp only [c,s.injective.eq_iff]
  have off (i : Fin 6) (h4 : i ≠ 4) (h5 : i ≠ 5) : ev (X (s i)) = 0 :=
    (evX i).trans (if_neg (fun h => h.elim h4 h5))
  have v4 : ev (X (s 4)) = 1 := (evX 4).trans (if_pos (Or.inl rfl))
  have v5 : ev (X (s 5)) = 1 := (evX 5).trans (if_pos (Or.inr rfl))
  have remainder : ev (X (s 4)*X (s 5) - X (s 2)*X (s 3)) = 1 := by
    simp only [map_sub,map_mul,v4,v5,off 2 (by decide) (by decide),
      off 3 (by decide) (by decide),one_mul,zero_mul,sub_zero]
  apply (MvPolynomial.X_prime (i := s 0) (R := k)).irreducible.isRelPrime_iff_not_dvd.mpr
  rintro ⟨q,hq⟩
  apply (one_ne_zero : (1 : k) ≠ 0)
  calc
    (1 : k) = ev (X (s 4)*X (s 5) - X (s 2)*X (s 3)) := remainder.symm
    _ = ev (X (s 0) * q) := congrArg ev hq
    _ = ev (X (s 0)) * ev q := ev.map_mul _ _
    _ = 0 := (congrArg (· * ev q) (off 0 (by decide) (by decide))).trans (zero_mul _)

theorem prime_fourPfaffian {k : Type*} [Field k] (s : Fin 6 ↪ Fin 10) :
    Prime (fourPfaffian (k := k) s) := by
  classical
  let x (i : Fin 6) : MvPolynomial (Fin 10) k := X (s i)
  let g := x 4 * x 5 - x 2 * x 3
  have distinct {i j : Fin 6} (h : i ≠ j) : s i ≠ s j := fun e => h (s.injective e)
  have out₁ : s 1 ∉ (x 0).vars := by
    intro h
    exact distinct (by decide : (1 : Fin 6) ≠ 0) (by simpa only [x,vars_X,Finset.mem_singleton] using h)
  have out₂ : s 1 ∉ g.vars := by
    intro h
    have both := (MvPolynomial.vars_sub_subset (p := x 4 * x 5) (q := x 2 * x 3)) h
    rcases Finset.mem_union.mp both with h45 | h23
    · exact notMem_product_vars (k := k) (i := s 1) (a := s 4) (b := s 5)
        (distinct (by decide)) (distinct (by decide)) h45
    · exact notMem_product_vars (k := k) (i := s 1) (a := s 2) (b := s 3)
        (distinct (by decide)) (distinct (by decide)) h23
  have form : fourPfaffian (k := k) s = x 0 * X (s 1) + g := by
    change x 0 * x 1 - x 2 * x 3 + x 4 * x 5 = x 0 * x 1 + (x 4 * x 5 - x 2 * x 3)
    simp only [sub_eq_add_neg]
    exact (add_assoc _ _ _).trans (congrArg (x 0 * x 1 + ·) (add_comm _ _))
  rw [form]
  exact (MvPolynomial.irreducible_mul_X_add (x 0) g (s 1) (X_ne_zero (s 0))
    out₁ out₂ (pfaffian_relativePrime (k := k) s)).prime

end FanoThreefolds.PanelE.GenusSeven.Spinor
