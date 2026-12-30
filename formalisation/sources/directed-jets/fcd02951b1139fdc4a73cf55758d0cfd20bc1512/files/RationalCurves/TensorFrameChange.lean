import RationalCurves.TensorPolynomial
import RationalCurves.WeightedCharacters
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Functoriality of the block presentation

The coordinates of a vector change by c.toMatrix b from b to c. The
polynomial representing a tensor changes by the reverse matrix b.toMatrix c.
-/

open Module MvPolynomial
open scoped Classical
namespace RationalCurves.Weights
noncomputable section

variable {k r : ℕ} {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  (b c : Basis (Fin r) R T)

def blockHom (q : Fin k) :
    SymmetricAlgebra R (Dual R T) →ₐ[R] MvPolynomial (Index k r) R :=
  (rename (Prod.mk q)).comp (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toAlgHom

theorem blockHom_var (q : Fin k) (i : Fin r) :
    blockHom b q (SymmetricAlgebra.ι R _ (b.dualBasis i)) = X (q,i) := by
  change rename (Prod.mk q) ((SymmetricAlgebra.equivMvPolynomial b.dualBasis)
    (SymmetricAlgebra.ι R _ (b.dualBasis i))) = _
  rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, rename_X]

theorem dual_change (i : Fin r) :
    b.dualBasis i = ∑ j, (b.toMatrix c) i j • c.dualBasis j := by
  apply c.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Basis.dualBasis_apply_self, mul_ite, mul_one, mul_zero]
  simp [Basis.toMatrix_apply]

theorem block_change (q : Fin k) :
    blockHom c q = (substitute k (b.toMatrix c)).comp (blockHom b q) := by
  apply SymmetricAlgebra.algHom_ext
  apply b.dualBasis.ext
  intro i
  change blockHom c q (SymmetricAlgebra.ι R _ (b.dualBasis i)) =
    substitute k (b.toMatrix c) (blockHom b q (SymmetricAlgebra.ι R _ (b.dualBasis i)))
  rw [blockHom_var, substitute_X, dual_change b c i]
  simp only [map_sum, map_smul, blockHom_var]
  simp only [Algebra.smul_def, algebraMap_eq, linearForm]

theorem inBlock_change (q : Fin k) (n : ℕ) (p : symPower R T n) :
    inBlock c q n p = substitute k (b.toMatrix c) (inBlock b q n p) :=
  DFunLike.congr_fun (block_change b c q) p.val

variable [NeZero k] (W : Weights k) (m : ℕ)

theorem multiplyBlocks_change :
    W.multiplyBlocks c m = (substitute k (b.toMatrix c)).toLinearMap.comp (W.multiplyBlocks b m) := by
  apply (W.tensorBasis m b).ext
  rintro ⟨d,x⟩
  rw [W.tensorBasis_apply, LinearMap.comp_apply, W.multiplyBlocks_apply, W.multiplyBlocks_apply]
  simp only [AlgHom.toLinearMap_apply, map_prod, inBlock_change b c]

theorem tensor_change (v : W.polynomialBundleFibre m R T) :
    W.tensorEquiv m c v = W.pull m (b.toMatrix c) (W.tensorEquiv m b v) := by
  apply Subtype.ext
  rw [W.pull_val]
  have h : (W.space R r m).subtype.comp (W.tensorEquiv m c).toLinearMap =
      (substitute k (b.toMatrix c)).toLinearMap.comp
        ((W.space R r m).subtype.comp (W.tensorEquiv m b).toLinearMap) := by
    rw [tensor_multiply, tensor_multiply, multiplyBlocks_change b c]
  exact LinearMap.congr_fun h v

theorem tensor_det [NeZero r] :
    LinearMap.det (((W.tensorEquiv m b).symm.trans (W.tensorEquiv m c)).toLinearMap) =
      (b.toMatrix c).det ^ W.exponent r m := by
  have h : ((W.tensorEquiv m b).symm.trans (W.tensorEquiv m c)).toLinearMap =
      W.pull m (b.toMatrix c) := by
    apply LinearMap.ext
    intro v
    change W.tensorEquiv m c ((W.tensorEquiv m b).symm v) = _
    rw [tensor_change b c, LinearEquiv.apply_symm_apply]
  rw [h]
  exact W.character_eq m _

theorem tensor_det_inverse [NeZero r] :
    LinearMap.det (((W.tensorEquiv m b).symm.trans (W.tensorEquiv m c)).toLinearMap) *
      (c.toMatrix b).det ^ W.exponent r m = 1 := by
  rw [W.tensor_det, ← mul_pow, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip,
    Matrix.det_one, one_pow]

end
end RationalCurves.Weights
