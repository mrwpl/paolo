import RationalCurves.WeightedSymmetricPowers

/-! The symmetric tensor identification is multiplication of the embedded
homogeneous factors, rather than an arbitrary equivalence of free modules. -/

open Module PiTensorProduct DirectSum MvPolynomial
open scoped Classical TensorProduct
namespace RationalCurves
noncomputable section

theorem component_basis {R D : Type*} [CommRing R] [DecidableEq D] {M η : D → Type*}
    [∀ d, AddCommMonoid (M d)] [∀ d, Module R (M d)]
    (b : ∀ d, Basis (η d) R (M d)) (d : D) (x : η d) :
    DFinsupp.basis b ⟨d,x⟩ = DirectSum.lof R D M d (b d x) := by
  apply (DFinsupp.basis b).repr.injective
  rw [Basis.repr_self]
  ext ⟨e,y⟩
  change Finsupp.single (Sigma.mk d x) (1 : R) ⟨e,y⟩ =
    (b e).repr (DFinsupp.single d (b d x) e) y
  by_cases h : d = e
  · subst e
    simp [Finsupp.single_apply]
  · simp [h, Ne.symm h]

namespace Weights
variable {k r : ℕ} {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  (b : Basis (Fin r) R T)

def inBlock (q : Fin k) (n : ℕ) :
    symPower R T n →ₗ[R] MvPolynomial (Index k r) R :=
  (rename (Prod.mk q)).toLinearMap.comp
    ((homogeneousSubmodule _ R n).subtype.comp (symEquiv b n).toLinearMap)

theorem inBlock_monomial (q : Fin k) (n : ℕ) (d : SymIndex r n) :
    inBlock b q n (symBasis b n d) = ∏ i, (X (q,i)) ^ d.val i := by
  change rename (Prod.mk q) (symEquiv b n (symBasis b n d)).val = _
  rw [symBasis_coeff, monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [map_prod]

variable [NeZero k] (W : Weights k) (m : ℕ)

def multiplyBlocks :
    W.polynomialBundleFibre m R T →ₗ[R] MvPolynomial (Index k r) R :=
  DirectSum.toModule R _ _ (fun d : W.Multi m =>
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R (Fin k) _).compLinearMap
      (fun q => inBlock b q (d.val q))))

theorem multiplyBlocks_apply (d : W.Multi m) (v : ∀ q, ↥(symPower R T (d.val q))) :
    W.multiplyBlocks b m
      (DirectSum.lof R (W.Multi m) (fun a => ⨂[R] q : Fin k, ↥(symPower R T (a.val q)))
        d (PiTensorProduct.tprod R v)) = ∏ q, inBlock b q (d.val q) (v q) := by
  rw [multiplyBlocks, DirectSum.toModule_lof, PiTensorProduct.lift.tprod]
  rfl

theorem tensorBasis_apply (d : W.Multi m) (x : ∀ q, SymIndex r (d.val q)) :
    W.tensorBasis m b ⟨d,x⟩ =
      DirectSum.lof R (W.Multi m) (fun a => ⨂[R] q : Fin k, ↥(symPower R T (a.val q)))
        d (PiTensorProduct.tprod R (fun q => symBasis b (d.val q) (x q))) := by
  have h := component_basis
    (fun a : W.Multi m => Basis.piTensorProduct (fun q => symBasis b (a.val q))) d x
  rw [Basis.piTensorProduct_apply] at h
  exact h

theorem tensor_multiply :
    (W.space R r m).subtype.comp (W.tensorEquiv m b).toLinearMap = W.multiplyBlocks b m := by
  apply (W.tensorBasis m b).ext
  rintro ⟨d,x⟩
  change (W.tensorEquiv m b (W.tensorBasis m b ⟨d,x⟩)).val = _
  rw [W.tensor_monomial, monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type]
  rw [tensorBasis_apply, multiplyBlocks_apply]
  simp only [inBlock_monomial]
  rfl

end Weights
end
end RationalCurves
