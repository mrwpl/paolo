import FanoThreefolds.NativeGenusNineConstructionCellPolynomials
import FanoThreefolds.NativeGenusNineConstructionSymmetricDeterminant

open AlgebraicGeometry MvPolynomial Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

variable {k : Type u} [Field k]

noncomputable def boundaryPolynomial (k : Type u) [Field k] (m : Fin 3 → Bool) :
    MvPolynomial (Fin 6) k := graphValues m (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) k) 0

theorem boundaryPolynomial_formula (m : Fin 3 → Bool) :
    boundaryPolynomial k m =
      if m 0 then
        if m 1 then
          if m 2 then -Boundary.symThree k else Boundary.symTwo k 0 3 1
        else if m 2 then Boundary.symTwo k 0 5 2 else -X 0
      else if m 1 then
        if m 2 then Boundary.symTwo k 3 5 4 else -X 3
      else if m 2 then -X 5 else 1 := by
  let V : Fin 6 → MvPolynomial (Fin 6) k := MvPolynomial.X
  have two : (MvPolynomial.C (2 : k) : MvPolynomial (Fin 6) k) = 2 :=
    map_natCast (MvPolynomial.C : k →+* MvPolynomial (Fin 6) k) 2
  have leftEntry (i j : Fin 3) :
      halfBlock false (graph m V) i j =
        (if m j then -block V i j else if i = j then 1 else 0) := by
    change graph m V i (e j) = _
    cases h : m j
    · simpa only [chosen, h, Bool.false_eq_true, ite_false] using graph_chosen m V i j
    · simpa only [other, h, ite_true] using graph_other m V i j
  have h := (diagonal_minors (graph m V) (graphValues m V) (graphValues_expand m V)).1
  rw [boundaryPolynomial, ← h]
  cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;>
    simp [Matrix.det_fin_three, leftEntry, h0, h1, h2, slot, block,
      Boundary.symTwo, Boundary.symThree, Boundary.cubicRemainder, V, two] <;> ring

theorem prime_boundaryPolynomial (m : Fin 3 → Bool) (hm : chartIndex m ≠ 0) :
    Prime (boundaryPolynomial k m) := by
  rw [boundaryPolynomial_formula]
  cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;> simp only [ite_false, ite_true, Bool.false_eq_true] at *
  · exact (hm (by simp [chartIndex, chosen, h0, h1, h2]; rfl)).elim
  · exact (X_prime (R := k) (i := (5 : Fin 6))).neg
  · exact (X_prime (R := k) (i := (3 : Fin 6))).neg
  · exact (Boundary.irreducible_symTwo 3 5 4 (by decide) (by decide) (by decide)).prime
  · exact (X_prime (R := k) (i := (0 : Fin 6))).neg
  · exact (Boundary.irreducible_symTwo 0 5 2 (by decide) (by decide) (by decide)).prime
  · exact (Boundary.irreducible_symTwo 0 3 1 (by decide) (by decide) (by decide)).prime
  · exact (Boundary.irreducible_symThree (k := k)).prime.neg

theorem boundaryPolynomial_on_chart (m : Fin 3 → Bool) :
    substitution k m (dehomCoeff k (chartIndex m) (X 0)) = boundaryPolynomial k m :=
  substitution_dehom_X k m 0

end FanoThreefolds.PanelE.GenusNine.Transversal
