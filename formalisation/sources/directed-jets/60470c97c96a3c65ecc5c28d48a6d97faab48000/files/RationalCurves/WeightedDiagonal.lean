import RationalCurves.WeightedSubstitution

/-!
# The torus and central scalar calculations

Version 13, lines 90–94. The action of an arbitrary diagonal substitution
is diagonal in the monomial basis. Each column contributes the same power
by column symmetry. In particular the scalar acts with the ordinary degree,
including on blocks of unequal weights.
-/

open MvPolynomial Matrix

namespace RationalCurves.Weights
noncomputable section

variable {k r m : ℕ} [NeZero k] (W : Weights k) {R : Type*} [CommRing R]

theorem pull_basis (A : Matrix (Fin r) (Fin r) R) (M : W.Mon r m) :
    (W.pull m A (W.monomialBasis R r m M)).val =
      ∏ x : Index k r, linearForm A x ^ M.exp x := by
  rw [pull_val, basis_monomial, substitute, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

omit [NeZero k] in
theorem form_diagonal (d : Fin r → R) (x : Index k r) :
    linearForm (diagonal d) x = C (d x.2) * X x := by
  rcases x with ⟨q,i⟩
  simp [linearForm, diagonal_apply, apply_ite C, ite_mul]

theorem pull_diagonal (d : Fin r → R) (M : W.Mon r m) :
    W.pull m (diagonal d) (W.monomialBasis R r m M) =
      (∏ x : Index k r, d x.2 ^ M.exp x) • W.monomialBasis R r m M := by
  apply Subtype.ext
  rw [pull_basis, Submodule.coe_smul_of_tower, basis_monomial, smul_eq_C_mul,
      monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [form_diagonal, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow, W.multi_apply]

theorem pull_scalar (a : R) (M : W.Mon r m) :
    W.pull m (diagonal (fun _ : Fin r => a)) (W.monomialBasis R r m M) =
      a ^ W.degree M • W.monomialBasis R r m M := by
  rw [W.pull_diagonal, Finset.prod_pow_eq_pow_sum]
  rfl

/-- Product of the eigenvalues of any diagonal substitution. -/
theorem diagonal_product (m : ℕ) (d : Fin r → R) :
    W.character m r R (diagonal d) =
      ∏ M : W.Mon r m, ∏ x : Index k r, d x.2 ^ M.exp x := by
  classical
  change LinearMap.det (W.pull m (diagonal d)) = _
  rw [← LinearMap.det_toMatrix (W.monomialBasis R r m), ← Matrix.det_diagonal]
  congr 1
  ext M N
  rw [LinearMap.toMatrix_apply, W.pull_diagonal, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self_apply, Matrix.diagonal_apply]
  by_cases e : M = N
  · subst N; simp
  · simp [e, Ne.symm e]

theorem character_scalar (m r : ℕ) (a : R) :
    W.character m r R (diagonal fun _ : Fin r => a) = a ^ ∑ M : W.Mon r m, W.degree M := by
  rw [W.diagonal_product]
  simp only [Finset.prod_pow_eq_pow_sum, degree]

theorem character_diagonal (m : ℕ) [NeZero r] (d : Fin r → R) :
    W.character m r R (diagonal d) = (diagonal d).det ^ W.exponent r m := by
  rw [W.diagonal_product, Matrix.det_diagonal]
  have split (M : W.Mon r m) := Fintype.prod_prod_type_right (fun x : Index k r => d x.2 ^ M.exp x)
  simp_rw [split]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finset.prod_pow_eq_pow_sum]
  rw [← W.column_eq m i]
  rfl

/-- Scalar comparison of the two exponents in line 94. -/
theorem scalar_comparison (m r : ℕ) [NeZero r] (a : R) :
    (a ^ r) ^ W.exponent r m = ∏ M : W.Mon r m, a ^ W.degree M := by
  rw [Finset.prod_pow_eq_pow_sum, ← W.character_scalar, W.character_diagonal,
    Matrix.det_diagonal]
  simp

end
end RationalCurves.Weights
