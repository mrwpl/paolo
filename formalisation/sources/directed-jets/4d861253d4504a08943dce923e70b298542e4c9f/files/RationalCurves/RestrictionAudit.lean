import RationalCurves.WedgeRestriction

/-! Independent type checks of coefficient change on the symmetric tensors and their determinant. -/

open Module PiTensorProduct DirectSum exteriorPower
open scoped Classical TensorProduct
namespace RationalCurves.Weights
noncomputable section

variable {k r : ℕ} [NeZero k] {R S : Type*} [CommRing R] [CommRing S]
  (σ : R →+* S) {T U : Type*} [AddCommGroup T] [Module R T] [AddCommGroup U] [Module S U]
  (b : Basis (Fin r) R T) (c : Basis (Fin r) S U) (W : Weights k) (m : ℕ)

local instance expandedAdd (W : Weights k) (m : ℕ) (R T : Type*) [CommRing R]
    [AddCommGroup T] [Module R T] :
    AddCommGroup (⨁ d : {i : Fin k → ℕ // ∑ q, W.w q * i q = m},
      ⨂[R] q : Fin k, ↥((LinearMap.range (SymmetricAlgebra.ι R (Dual R T))) ^ (d.val q))) :=
  Module.addCommMonoidToAddCommGroup R

def coefficient_map_checked :
    (⨁ d : {i : Fin k → ℕ // ∑ q, W.w q * i q = m},
      ⨂[R] q : Fin k, ↥((LinearMap.range (SymmetricAlgebra.ι R (Dual R T))) ^ (d.val q)))
      →ₛₗ[σ]
    (⨁ d : {i : Fin k → ℕ // ∑ q, W.w q * i q = m},
      ⨂[S] q : Fin k, ↥((LinearMap.range (SymmetricAlgebra.ι S (Dual S U))) ^ (d.val q))) :=
  W.tensorRestrict σ b c m

theorem coefficient_independence_checked (e : Basis (Fin r) R T) (e' : Basis (Fin r) S U)
    (f : T →ₛₗ[σ] U) (h : ∀ i, f (b i) = c i) (he : ∀ i, f (e i) = e' i) :
    W.coefficient_map_checked σ b c m = W.coefficient_map_checked σ e e' m :=
  W.tensorRestrict_independent σ b c m e e' f h he

theorem exterior_restriction_checked [NeZero r]
    (v : Fin (Fintype.card (W.Mon r m)) → W.polynomialBundleFibre m R T) :
    (W.tensorTopFrame c m).symm
        (σ (W.tensorTopFrame b m (ιMulti R (W.count r m) v))) =
      ιMulti S (W.count r m) (fun i => (W.coefficient_map_checked σ b c m (v i) : W.polynomialBundleFibre m S U)) :=
  W.tensorTop_restrict σ b c m v

theorem comparison_checked [NeZero r]
    (v : ⋀[R]^(Fintype.card (W.Mon r m)) (W.polynomialBundleFibre m R T)) :
    W.determinantLine m c ((W.tensorTopFrame c m).symm (σ (W.tensorTopFrame b m v))) =
      (dualPowerFrame c (∑ M : W.Mon r m, ∑ q : Fin k, M.exp (q, (0 : Fin r)))).symm
        (σ (dualPowerFrame b (W.exponent r m) (W.determinantLine m b v))) :=
  W.determinant_restrict σ b c m v

#check @coefficient_independence_checked
#check @tensorRestrict_pure
#check @exterior_restriction_checked
#check @comparison_checked
#print axioms restrict_repr
#print axioms restrict_matrix
#print axioms restrict_det
#print axioms restrict_substitution
#print axioms restrictPolynomial_repr
#print axioms restrictPolynomial_basis
#print axioms restrictSym_block
#print axioms tensorRestrict_val
#print axioms tensorRestrict_independent
#print axioms tensorRestrict_pure
#print axioms restrictLine_apply
#print axioms wedge_restrict
#print axioms wedge_restrict_unique
#print axioms restrictMonomialFrame
#print axioms tensorTop_restrict
#print axioms determinant_restrict
#print axioms coefficient_map_checked
#print axioms coefficient_independence_checked
#print axioms exterior_restriction_checked
#print axioms comparison_checked

end
end RationalCurves.Weights
