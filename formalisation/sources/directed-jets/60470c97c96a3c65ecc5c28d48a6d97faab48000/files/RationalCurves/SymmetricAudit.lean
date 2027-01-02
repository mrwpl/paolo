import RationalCurves.TensorFrameChange

/-! Direct checks at the expanded types of the local module in version 13. -/

open Module MvPolynomial DirectSum PiTensorProduct
open scoped Classical TensorProduct
namespace RationalCurves.Weights
noncomputable section

variable {k r : ℕ} [NeZero k] {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  (W : Weights k) (m : ℕ) (b c : Basis (Fin r) R T)

def localPresentation :
    (⨁ d : {i : Fin k → ℕ // ∑ q, W.w q * i q = m},
       ⨂[R] q : Fin k,
        ↥((LinearMap.range (SymmetricAlgebra.ι R (Dual R T))) ^ (d.val q))) ≃ₗ[R]
      weightedHomogeneousSubmodule R (fun x : Fin k × Fin r => W.w x.1) m :=
  W.tensorEquiv m b

include b in
theorem tensor_rank_checked [Nontrivial R] :
    Module.finrank R
      (⨁ d : {i : Fin k → ℕ // ∑ q, W.w q * i q = m},
        ⨂[R] q : Fin k,
          ↥((LinearMap.range (SymmetricAlgebra.ι R (Dual R T))) ^ (d.val q))) =
      Fintype.card (W.Mon r m) :=
  W.tensor_rank m b

theorem tensor_transition_checked (v : W.polynomialBundleFibre m R T) :
    (W.localPresentation m c v).val =
      aeval (fun x : Fin k × Fin r => ∑ j : Fin r, C (b.repr (c j) x.2) * X (x.1,j))
        (W.localPresentation m b v).val :=
  congrArg Subtype.val (W.tensor_change b c m v)

theorem tensor_det_checked [NeZero r] :
    LinearMap.det (((W.localPresentation m b).symm.trans
      (W.localPresentation m c)).toLinearMap) *
      (Matrix.of fun i j => c.repr (b j) i).det ^
        (∑ M : W.Mon r m, ∑ q : Fin k, M.exp (q, (0 : Fin r))) = 1 :=
  W.tensor_det_inverse b c m

#check @symPower_map
#check @localPresentation
#check @tensor_multiply
#check @tensor_transition_checked
#check @tensor_det_checked
#print axioms assemble_bijective
#print axioms tensorEquiv
#print axioms tensor_monomial
#print axioms tensor_multiply
#print axioms tensor_rank
#print axioms dual_change
#print axioms block_change
#print axioms multiplyBlocks_change
#print axioms tensor_change
#print axioms tensor_det
#print axioms tensor_det_inverse
#print axioms localPresentation
#print axioms tensor_rank_checked
#print axioms tensor_transition_checked
#print axioms tensor_det_checked

end
end RationalCurves.Weights
