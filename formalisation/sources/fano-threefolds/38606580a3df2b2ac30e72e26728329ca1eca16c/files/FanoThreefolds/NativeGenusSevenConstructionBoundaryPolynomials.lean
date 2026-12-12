import FanoThreefolds.NativeGenusSevenConstructionBoundaryFrameScalar
import FanoThreefolds.NativeGenusSevenConstructionBoundaryPfaffian

open MvPolynomial
namespace FanoThreefolds.PanelE.GenusSeven.Spinor

private def edgeIndices : Fin 5 → (Fin 6 ↪ Fin 10) := ![
  ⟨![4,9,5,8,6,7], by decide⟩,
  ⟨![1,9,2,8,3,7], by decide⟩,
  ⟨![0,9,2,6,3,5], by decide⟩,
  ⟨![0,8,1,6,3,4], by decide⟩,
  ⟨![0,7,1,5,2,4], by decide⟩]

/-- The scalar hyperplane of the half-spin space is cut on each of the fifteen
other charts by one prime element in the actual free graph coordinates. -/
theorem prime_scalar_polynomial {k : Type*} [Field k] (j : Fin 16) (hj : j ≠ 0) :
    Prime (chartVector j (X (R := k)) 0) := by
  rw [chartVector,frame_inverse_scalar]
  fin_cases j
  · exact (hj rfl).elim
  · exact (MvPolynomial.X_prime (R := k) (i := (0 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (1 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (2 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (3 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (4 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (5 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (6 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (7 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (8 : Fin 10))).neg
  · exact (MvPolynomial.X_prime (R := k) (i := (9 : Fin 10))).neg
  · exact (prime_fourPfaffian (k := k) (edgeIndices 0))
  · exact (prime_fourPfaffian (k := k) (edgeIndices 1)).neg
  · exact (prime_fourPfaffian (k := k) (edgeIndices 2))
  · exact (prime_fourPfaffian (k := k) (edgeIndices 3)).neg
  · exact (prime_fourPfaffian (k := k) (edgeIndices 4))

end FanoThreefolds.PanelE.GenusSeven.Spinor
