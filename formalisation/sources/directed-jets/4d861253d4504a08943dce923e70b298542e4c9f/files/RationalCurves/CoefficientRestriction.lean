import RationalCurves.WeightedDeterminantLine

/-!
# Restrictions in compatible frames

On subopens of a trivializing open the rings of coefficients change. All
identities here hold for arbitrary ring maps, including non-injective maps.
We do not identify a restriction of sections with a linear map over a field.
-/

open Module MvPolynomial
namespace RationalCurves.Weights
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
  {T U : Type*} [AddCommGroup T] [Module R T] [AddCommGroup U] [Module S U]
  {ι : Type*} [Fintype ι] (b : Basis ι R T) (c : Basis ι S U)

theorem restrict_repr (f : T →ₛₗ[σ] U) (hf : ∀ i, f (b i) = c i)
    (x : T) (i : ι) : c.repr (f x) i = σ (b.repr x i) := by
  classical
  have h := congrArg f (b.sum_repr x)
  simp only [map_sum, map_smulₛₗ, hf] at h
  rw [← h]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem restrict_matrix [DecidableEq ι] (f : T →ₛₗ[σ] U) (hf : ∀ i, f (b i) = c i)
    (v : ι → T) :
    c.toMatrix (f ∘ v) = σ.mapMatrix (b.toMatrix v) := by
  ext i j
  exact restrict_repr σ b c f hf (v j) i

theorem restrict_det [DecidableEq ι] (f : T →ₛₗ[σ] U) (hf : ∀ i, f (b i) = c i)
    (v : ι → T) :
    (c.toMatrix (f ∘ v)).det = σ (b.toMatrix v).det := by
  rw [restrict_matrix σ b c f hf, RingHom.map_det]

variable {k r : ℕ}

theorem restrict_substitution (A : Matrix (Fin r) (Fin r) R) (p : MvPolynomial (Index k r) R) :
    MvPolynomial.map σ (substitute k A p) =
      substitute k (σ.mapMatrix A) (MvPolynomial.map σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [substitute_C, map_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, substitute_X, map_X, linearForm, map_sum, map_C,
      RingHom.mapMatrix_apply, Matrix.map_apply]

variable [NeZero k] (W : Weights k) (m : ℕ)

/-- Coefficient restriction in the full weight piece. -/
def restrictPolynomial (r : ℕ) : W.space R r m →ₛₗ[σ] W.space S r m where
  toFun p := ⟨MvPolynomial.map σ p.val, by
    intro d hd
    apply p.property
    exact fun h => hd (by rw [coeff_map, h, map_zero])⟩
  map_add' p q := Subtype.ext (map_add _ _ _)
  map_smul' a p := by
    apply Subtype.ext
    change MvPolynomial.map σ (a • p.val) = σ a • MvPolynomial.map σ p.val
    rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]

theorem restrictPolynomial_repr (p : W.space R r m) (M : W.Mon r m) :
    (W.monomialBasis S r m).repr (W.restrictPolynomial σ m r p) M =
      σ ((W.monomialBasis R r m).repr p M) := by
  rw [W.repr_coeff, W.repr_coeff]
  exact coeff_map _ _ _

theorem restrictPolynomial_basis (M : W.Mon r m) :
    W.restrictPolynomial σ m r (W.monomialBasis R r m M) = W.monomialBasis S r m M := by
  apply Subtype.ext
  change MvPolynomial.map σ (W.monomialBasis R r m M).val = _
  rw [basis_monomial, map_monomial, map_one, basis_monomial]

end
end RationalCurves.Weights
