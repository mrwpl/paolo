import RationalCurves.DirectedJetDeterminants

/-! Direct check on all the coefficients on and below the degree threshold. -/
open Matrix MvPolynomial
open scoped Classical
namespace RationalCurves.Weights

variable {k r : ℕ} [NeZero k] (W : Weights k)
  {R : Type*} [CommRing R] (m : ℕ) (g : GL (Fin r) R) (Φ : W.Correction r R)

theorem block_checked (M N : W.Mon r m)
    (h : (∑ x, M.exp x) ≤ ∑ x, N.exp x) :
    coeff (Finsupp.equivFunOnFinite.symm M.exp)
      (∏ x : Fin k × Fin r, ((∑ j : Fin r, C ((g⁻¹).val x.2 j) * X (x.1, j)) +
        Φ.term x) ^ N.exp x) =
    coeff (Finsupp.equivFunOnFinite.symm M.exp)
      (∏ x : Fin k × Fin r, (∑ j : Fin r, C ((g⁻¹).val x.2 j) * X (x.1, j)) ^ N.exp x) := by
  have e := W.equal_entry m g Φ M N h
  rw [W.corrected_entry, W.frameMatrix_entry] at e
  exact e

theorem determinant_checked [NeZero r] :
    Matrix.det (Matrix.of (fun M N : W.Mon r m =>
      coeff (Finsupp.equivFunOnFinite.symm M.exp)
        (∏ x : Fin k × Fin r, ((∑ j : Fin r, C ((g⁻¹).val x.2 j) * X (x.1, j)) +
          Φ.term x) ^ N.exp x))) =
    (g.det ^ (-((∑ M : W.Mon r m, ∑ q, M.exp (q, (0 : Fin r)) : ℕ) : ℤ)) : Rˣ).val := by
  refine Eq.trans ?_ ((W.corrected_det m g Φ).trans
    (congrArg Units.val (W.frameMatrix_det m g)))
  apply congrArg Matrix.det
  ext M N
  exact (W.corrected_entry m g Φ M N).symm

#check block_checked
#check determinant_checked
#check @nonlinear_overlap
#print axioms earlier
#print axioms corrected_preserves
#print axioms monomial_leading
#print axioms corrected_triangular
#print axioms equal_entry
#print axioms corrected_det
#print axioms nonlinear_determinant
#print axioms nonlinear_overlap
#print axioms block_checked
#print axioms determinant_checked

end RationalCurves.Weights
