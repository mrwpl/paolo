module
public import StacksFrontier.RingTheory.Smooth.JacobianCriterion
import all StacksFrontier.RingTheory.Smooth.JacobianCriterion

open MvPolynomial

namespace FanoThreefolds

/-- For two equations it suffices that their two-by-two Jacobian minors
avoid each prime of the quotient. The forward Jacobian test does not require
a separate fibre-dimension computation. -/
public theorem smooth_quotient_of_two_jacobian_minors {k : Type*} [Field k] {n : ℕ}
    (v : Fin 2 → MvPolynomial (Fin n) k)
    (minors : ∀ q : PrimeSpectrum (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range v)),
      ∃ e : Fin 2 ↪ Fin n, Ideal.Quotient.mk (Ideal.span (Set.range v))
        (pderiv (e 0) (v 0) * pderiv (e 1) (v 1) -
         pderiv (e 0) (v 1) * pderiv (e 1) (v 0)) ∉ q.asIdeal) :
    Algebra.Smooth k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range v)) := by
  classical
  let I := Ideal.span (Set.range v)
  let A := MvPolynomial (Fin n) k ⧸ I
  let P : Algebra.Presentation k A (Fin n) (Fin 2) := Algebra.Presentation.naive (v := v)
  letI : Algebra.FinitePresentation k A := P.finitePresentation_of_isFinite
  have quotientMap (x : MvPolynomial (Fin n) k) : algebraMap P.Ring A x = Ideal.Quotient.mk I x := by
    rw [Algebra.Generators.algebraMap_apply]
    have h : (MvPolynomial.aeval P.val : MvPolynomial (Fin n) k →ₐ[k] A) = Ideal.Quotient.mkₐ k I := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [P, Algebra.Presentation.naive, Algebra.Generators.naive_val]
      rfl
    exact DFunLike.congr_fun h x
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr ?_),
    P.finitePresentation_of_isFinite⟩
  intro q
  obtain ⟨e, h⟩ := minors q
  apply Stacks.Smooth.JacobianCriterion.isSmoothAt_of_jacobian_notMem P q.asIdeal e
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
  simp only [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change algebraMap P.Ring A (pderiv (e 0) (v 0) * pderiv (e 1) (v 1) -
    pderiv (e 0) (v 1) * pderiv (e 1) (v 0)) ∉ q.asIdeal
  rwa [quotientMap]

end FanoThreefolds
