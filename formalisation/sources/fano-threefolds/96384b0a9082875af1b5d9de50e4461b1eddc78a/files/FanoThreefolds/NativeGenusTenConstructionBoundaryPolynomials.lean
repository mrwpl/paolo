import FanoThreefolds.NativeGenusTenConstructionChartVectors
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.NormNum

open MvPolynomial
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
variable (k : Type*) [Field k]

/-- The normalized coordinate x_b on the pivot x_a. -/
def pivotPolynomial (a b : Fin 6) : MvPolynomial (Fin 5) k :=
  chartVector a X (pivotIndex b)

theorem eval_pivotPolynomial (a b : Fin 6) (v : Fin 5 → k) :
    eval₂Hom (RingHom.id k) v (pivotPolynomial k a b) = chartVector a v (pivotIndex b) := by
  let φ := eval₂Hom (RingHom.id k) v
  have vars : φ ∘ X = v := funext fun t => eval₂Hom_X' _ _ t
  exact congrFun ((chartVector_map φ a X).trans (congrArg (chartVector a) vars)) (pivotIndex b)

private theorem not_dvd_sample (a b : Fin 6) (v : Fin 5 → k)
    (zero : chartVector a v (pivotIndex b) = 0) (nz : chartVector a v 0 ≠ 0) :
    ¬ pivotPolynomial k a b ∣ pivotPolynomial k a 0 := by
  rintro ⟨g, e⟩
  have h := congrArg (eval₂Hom (RingHom.id k) v) e
  rw [map_mul, eval_pivotPolynomial, eval_pivotPolynomial, zero, zero_mul] at h
  exact nz h

theorem boundary_prime_one : Prime (pivotPolynomial k 1 0) :=
  MvPolynomial.X_prime (R := k) (i := (3 : Fin 5))

theorem boundary_prime_five : Prime (pivotPolynomial k 5 0) :=
  (MvPolynomial.X_prime (R := k) (i := (0 : Fin 5))).neg

/-- On x₃ the overlap coordinate x₁ is e, and setting it to zero leaves
the nonzero cubic -f³ in the boundary equation. -/
theorem edge_three_one :
    Prime (pivotPolynomial k 3 1) ∧ ¬ pivotPolynomial k 3 1 ∣ pivotPolynomial k 3 0 := by
  refine ⟨MvPolynomial.X_prime (R := k) (i := (0 : Fin 5)), ?_⟩
  let v : Fin 5 → k := ![0, 1, 0, 0, 0]
  apply not_dvd_sample k 3 1 v rfl
  change graph v 4 ≠ 0
  simp [graph, v]

/-- On x₄ the overlap coordinate x₅ is j. -/
theorem edge_four_five :
    Prime (pivotPolynomial k 4 5) ∧ ¬ pivotPolynomial k 4 5 ∣ pivotPolynomial k 4 0 := by
  refine ⟨MvPolynomial.X_prime (R := k) (i := (3 : Fin 5)), ?_⟩
  let v : Fin 5 → k := ![0, 0, 1, 0, 0]
  apply not_dvd_sample k 4 5 v rfl
  change graph v 3 ≠ 0
  simp [graph, v]

/-- On the opposite pivot x₂, the coordinate x₃ is j and the boundary
quadratic remains nonzero at e = f = i = j = 0, h = 1. -/
theorem edge_two_three :
    Prime (pivotPolynomial k 2 3) ∧ ¬ pivotPolynomial k 2 3 ∣ pivotPolynomial k 2 0 := by
  refine ⟨MvPolynomial.X_prime (R := k) (i := (3 : Fin 5)), ?_⟩
  let v : Fin 5 → k := ![0, 0, 0, 0, 1]
  apply not_dvd_sample k 2 3 v rfl
  change graph v 2 ≠ 0
  simp [graph, v]

/-- The six mixed coordinates at this point are (0,1,2,-1,-2,1). -/
def boundaryParameters : Fin 5 → k := ![1, 1, 1, 0, 2]

theorem boundary_sample_zero :
    eval₂Hom (RingHom.id k) (boundaryParameters k) (pivotPolynomial k 1 0) = 0 :=
  eval_pivotPolynomial k 1 0 (boundaryParameters k)

theorem boundary_sample_nonzero [CharZero k] (i : Fin 6) (hi : i ≠ 0) :
    eval₂Hom (RingHom.id k) (boundaryParameters k) (pivotPolynomial k 1 i) ≠ 0 := by
  rw [eval_pivotPolynomial]
  let v := boundaryParameters k
  fin_cases i
  · exact (hi rfl).elim
  · change graph v 0 ≠ 0
    simp [graph]
  · change graph v 4 ≠ 0
    norm_num [graph, v, boundaryParameters]
  · change -graph v 5 ≠ 0
    simp [graph, v, boundaryParameters]
  · change graph v 2 ≠ 0
    norm_num [graph, v, boundaryParameters]
  · change -graph v 3 ≠ 0
    simp [graph, v, boundaryParameters]

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
