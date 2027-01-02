import RationalCurves.ChartCoefficients

/-! Independent checks for the coefficient recursion, active graph-of-L branch. -/

open Polynomial
namespace RationalCurves.Jets
variable {K I J : Type*} [Field K]

theorem free_case_checked [IsEmpty J] (F : (J → K[X]) → J → K[X]) (k : ℕ) :
    ∃! w : J → K[X], (∀ j, (w j).coeff 0 = 0) ∧ (∀ j, (w j).natDegree ≤ k) ∧
      ∀ j, X^k ∣ derivative (w j) - F w j := by
  simpa only [Solves, reduce_eq_iff] using no_transverse F k

variable [Fintype I] [CharZero K]

theorem transverse_checked (L : J → I → MvPolynomial (I ⊕ J) K)
    (u : I → K[X]) (k : ℕ) :
    ∃! w : J → K[X], (∀ j, (w j).coeff 0 = 0) ∧ (∀ j, (w j).natDegree ≤ k) ∧
      ∀ j, X^k ∣ derivative (w j) -
        ∑ i, MvPolynomial.eval₂Hom C (Sum.elim u w) (L j i) * derivative (u i) := by
  simpa only [Solves, reduce_eq_iff, polyRhs, graphRhs] using polynomial_chart L u k

omit [CharZero K] in
theorem recurrence_checked (L : J → I → MvPolynomial (I ⊕ J) K)
    (u : I → K[X]) (k : ℕ) (w : J → K[X]) (h : Solves (polyRhs L u) k w)
    (j : J) (n : ℕ) (hn : n < k) :
    (w j).coeff (n+1) * (n+1 : K) =
      (∑ i, MvPolynomial.eval₂Hom C (Sum.elim u w) (L j i) * derivative (u i)).coeff n :=
  h.coefficient j n hn

#check free_case_checked
#check transverse_checked
#check recurrence_checked
#check @universal_solution
#print axioms extend_solution
#print axioms unique_solution
#print axioms solve_by_coefficients
#print axioms graph_compatible
#print axioms no_transverse
#print axioms poly_compatible
#print axioms polynomial_chart
#print axioms block_map
#print axioms map_rhs
#print axioms map_solution
#print axioms universal_solution
#print axioms free_case_checked
#print axioms transverse_checked
#print axioms recurrence_checked

end RationalCurves.Jets
