module
public import StacksFrontier.RingTheory.Smooth.JacobianCriterion
import all StacksFrontier.RingTheory.Smooth.JacobianCriterion

open MvPolynomial

namespace FanoThreefolds.PanelE.GenusFive

/-- The forward Jacobian criterion at all primes, for the given finite presentation. -/
public theorem smooth_quotient_of_jacobian_minors {k : Type*} [Field k] {m n : ℕ}
    (v : Fin m → MvPolynomial (Fin n) k)
    (minors : ∀ q : PrimeSpectrum (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range v)),
      ∃ e : Fin m ↪ Fin n, Ideal.Quotient.mk (Ideal.span (Set.range v))
        (Matrix.of fun i j : Fin m => pderiv (e i) (v j)).det ∉ q.asIdeal) :
    Algebra.Smooth k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range v)) := by
  classical
  let I := Ideal.span (Set.range v)
  let A := MvPolynomial (Fin n) k ⧸ I
  let P : Algebra.Presentation k A (Fin n) (Fin m) := Algebra.Presentation.naive (v := v)
  letI : Algebra.FinitePresentation k A := P.finitePresentation_of_isFinite
  have quotientMap (x : MvPolynomial (Fin n) k) : algebraMap P.Ring A x = Ideal.Quotient.mk I x := by
    rw [Algebra.Generators.algebraMap_apply]
    have h : (MvPolynomial.aeval P.val : MvPolynomial (Fin n) k →ₐ[k] A) = Ideal.Quotient.mkₐ k I := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [P, Algebra.Presentation.naive, Algebra.Generators.naive_val]
      rfl
    exact DFunLike.congr_fun h x
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr ?_), P.finitePresentation_of_isFinite⟩
  intro q
  obtain ⟨e,he⟩ := minors q
  let T := Algebra.PreSubmersivePresentation.mk P e e.injective
  have entries : T.jacobiMatrix = Matrix.of (fun i j : Fin m => pderiv (e i) (v j)) := by
    apply Matrix.ext
    intro i j
    exact Algebra.PreSubmersivePresentation.jacobiMatrix_apply T i j
  apply Stacks.Smooth.JacobianCriterion.isSmoothAt_of_jacobian_notMem P q.asIdeal e
  change T.jacobian ∉ q.asIdeal
  rwa [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,entries,quotientMap]

end FanoThreefolds.PanelE.GenusFive
