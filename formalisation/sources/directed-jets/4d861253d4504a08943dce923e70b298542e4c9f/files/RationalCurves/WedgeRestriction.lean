import RationalCurves.TensorRestriction

/-! The top wedge and the tensor-power determinant commute with coefficient change. -/

open Module exteriorPower PiTensorProduct
open scoped Classical TensorProduct
namespace RationalCurves.Weights
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
  {T U : Type*} [AddCommGroup T] [Module R T] [AddCommGroup U] [Module S U]
  {k r : ℕ} (b : Basis (Fin r) R T) (c : Basis (Fin r) S U)

/-- Coordinates on a free line give its restriction, even for a non-flat ring map. -/
def restrictLine {L M : Type*} [AddCommMonoid L] [Module R L] [AddCommMonoid M] [Module S M]
    (e : L ≃ₗ[R] R) (e' : M ≃ₗ[S] S) : L →ₛₗ[σ] M where
  toFun v := e'.symm (σ (e v))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by rw [map_smul, smul_eq_mul, map_mul, ← smul_eq_mul, map_smul]

theorem restrictLine_apply {L M : Type*} [AddCommMonoid L] [Module R L]
    [AddCommMonoid M] [Module S M] (e : L ≃ₗ[R] R) (e' : M ≃ₗ[S] S) (v : L) :
    e' (restrictLine σ e e' v) = σ (e v) :=
  LinearEquiv.apply_symm_apply _ _

theorem wedge_restrict (f : T →ₛₗ[σ] U) (hf : ∀ i, f (b i) = c i) (v : Fin r → T) :
    restrictLine σ (topFrame b) (topFrame c) (ιMulti R r v) = ιMulti S r (f ∘ v) := by
  apply (topFrame c).injective
  rw [restrictLine_apply, topFrame_apply, topFrame_apply, restrict_det σ b c f hf]

theorem wedge_restrict_unique (f : T →ₛₗ[σ] U) (hf : ∀ i, f (b i) = c i)
    (g : (⋀[R]^r T) →ₛₗ[σ] (⋀[S]^r U))
    (hg : ∀ v : Fin r → T, g (ιMulti R r v) = ιMulti S r (f ∘ v)) :
    g = restrictLine σ (topFrame b) (topFrame c) := by
  apply LinearMap.ext
  intro x
  have eq : topFrame b x • ιMulti R r b = x := (topFrame b).symm_apply_apply x
  conv_lhs => rw [← eq, map_smulₛₗ, hg]
  conv_rhs => rw [← eq, map_smulₛₗ, wedge_restrict σ b c f hf]

variable [NeZero k] [NeZero r] (W : Weights k) (m : ℕ)

theorem restrictMonomialFrame (i : Fin (W.count r m)) :
    W.restrictPolynomial σ m r (W.monomialFrame m R r i) = W.monomialFrame m S r i := by
  let e := Fintype.equivFin (W.Mon r m)
  exact (congrArg (W.restrictPolynomial σ m r)
    ((W.monomialBasis R r m).reindex_apply e i)).trans
    ((W.restrictPolynomial_basis σ m (e.symm i)).trans
      ((W.monomialBasis S r m).reindex_apply e i).symm)

set_option maxHeartbeats 800000 in
theorem tensorTop_restrict (v : Fin (W.count r m) → W.polynomialBundleFibre m R T) :
    restrictLine σ (W.tensorTopFrame b m) (W.tensorTopFrame c m)
        (ιMulti R (W.count r m) v) =
      ιMulti S (W.count r m) (W.tensorRestrict σ b c m ∘ v) := by
  apply (W.tensorTopFrame c m).injective
  refine (restrictLine_apply σ (W.tensorTopFrame b m) (W.tensorTopFrame c m) _).trans ?_
  change σ (topFrame (W.monomialFrame m R r)
    (exteriorPower.map _ (W.tensorEquiv m b).toLinearMap (ιMulti _ _ v))) =
    topFrame (W.monomialFrame m S r)
      (exteriorPower.map _ (W.tensorEquiv m c).toLinearMap (ιMulti _ _ _))
  rw [map_apply_ιMulti, map_apply_ιMulti, topFrame_apply, topFrame_apply]
  have h : (W.tensorEquiv m c).toLinearMap ∘ (W.tensorRestrict σ b c m ∘ v) =
      W.restrictPolynomial σ m r ∘ ((W.tensorEquiv m b).toLinearMap ∘ v) := by
    funext j
    exact Subtype.ext (W.tensorRestrict_val σ b c m (v j))
  rw [h, restrict_det σ _ _ _ (W.restrictMonomialFrame σ m)]

set_option maxHeartbeats 800000 in
theorem determinant_restrict (v : ⋀[R]^(W.count r m) (W.polynomialBundleFibre m R T)) :
    W.determinantLine m c
        (restrictLine σ (W.tensorTopFrame b m) (W.tensorTopFrame c m) v) =
      restrictLine σ (dualPowerFrame b (W.exponent r m)) (dualPowerFrame c (W.exponent r m))
        (W.determinantLine m b v) := by
  apply (dualPowerFrame c (W.exponent r m)).injective
  refine Eq.trans ?_ (restrictLine_apply σ (dualPowerFrame b (W.exponent r m))
    (dualPowerFrame c (W.exponent r m)) _).symm
  simp only [determinantLine, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact restrictLine_apply σ (W.tensorTopFrame b m) (W.tensorTopFrame c m) v

end
end RationalCurves.Weights
