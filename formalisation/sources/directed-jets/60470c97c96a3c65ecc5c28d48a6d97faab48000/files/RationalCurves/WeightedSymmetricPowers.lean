import RationalCurves.SymmetricComponents
import RationalCurves.WeightedPolynomialBasis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.DirectSum.Basis

/-!
# The local direct sum of tensor products in version 13, lines 63–75

An array of monomial exponents decomposes uniquely into a multidegree
and one homogeneous monomial in each block. This identifies the actual
tensor/direct sum basis of the symmetric pieces of the dual with the
weight-m basis in the joint polynomial ring.
-/

open Module DirectSum PiTensorProduct MvPolynomial
open scoped Classical TensorProduct
namespace RationalCurves.Weights
noncomputable section
variable {k : ℕ} [NeZero k] (W : Weights k) (r m : ℕ)

abbrev Multi := {d : Fin k → ℕ // ∑ q, W.w q * d q = m}

abbrev Pieces := Σ d : W.Multi m, ∀ q, SymIndex r (d.val q)

def assemble (p : W.Pieces r m) : W.Mon r m where
  exp x := (p.2 x.1).val x.2
  total := by
    rw [weight, Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) p.1.property
    change ∑ i, W.w q * (p.2 q).val i = W.w q * p.1.val q
    rw [← Finset.mul_sum, ← Finsupp.degree_eq_sum, (p.2 q).property]

theorem assemble_bijective : Function.Bijective (W.assemble r m) := by
  constructor
  · rintro ⟨d,D⟩ ⟨e,E⟩ h
    have he (q : Fin k) : (D q).val = (E q).val := by
      ext i
      exact congrArg (fun M : W.Mon r m => M.exp (q,i)) h
    have hde : d = e := by
      apply Subtype.ext
      funext q
      exact (D q).property.symm.trans
        ((congrArg Finsupp.degree (he q)).trans (E q).property)
    subst e
    have h' : D = E := funext fun q => Subtype.ext (he q)
    rw [h']
  · intro M
    let row (q : Fin k) := Finsupp.equivFunOnFinite.symm (fun i => M.exp (q,i))
    let d : W.Multi m := ⟨fun q => (row q).degree, by
      refine Eq.trans ?_ M.total
      rw [weight, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      change W.w q * (row q).degree = ∑ i, W.w q * M.exp (q,i)
      rw [Finsupp.degree_eq_sum, Finset.mul_sum]
      rfl⟩
    exact ⟨⟨d, fun q => ⟨row q, rfl⟩⟩, rfl⟩

def pieceEquiv : W.Pieces r m ≃ W.Mon r m :=
  Equiv.ofBijective _ (W.assemble_bijective r m)

variable {r} {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T] (b : Basis (Fin r) R T)

abbrev polynomialBundleFibre (R T : Type*) [CommRing R] [AddCommGroup T] [Module R T] :=
  ⨁ d : W.Multi m, ⨂[R] q : Fin k, ↥(symPower R T (d.val q))

def tensorBasis : Basis (W.Pieces r m) R (W.polynomialBundleFibre m R T) :=
  DFinsupp.basis fun d : W.Multi m =>
    Basis.piTensorProduct fun q : Fin k => symBasis b (d.val q)

def tensorEquiv : W.polynomialBundleFibre m R T ≃ₗ[R] W.space R r m :=
  (W.tensorBasis m b).equiv (W.monomialBasis R r m) (W.pieceEquiv r m)

theorem tensor_monomial (p : W.Pieces r m) :
    (W.tensorEquiv m b (W.tensorBasis m b p)).val =
      monomial (W.multi (W.assemble r m p)) 1 := by
  rw [tensorEquiv, Basis.equiv_apply, basis_monomial]
  rfl

include b in
theorem tensor_rank [Nontrivial R] :
    Module.finrank R (W.polynomialBundleFibre m R T) = W.count r m :=
  (W.tensorEquiv m b).finrank_eq.trans (W.space_rank R r m)

end
end RationalCurves.Weights
