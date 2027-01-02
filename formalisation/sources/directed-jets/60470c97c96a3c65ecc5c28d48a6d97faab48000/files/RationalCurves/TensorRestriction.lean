import RationalCurves.CoefficientRestriction

/-! Coefficient restriction on the weighted direct sum of tensor products. -/

open Module MvPolynomial DirectSum PiTensorProduct
open scoped Classical TensorProduct
namespace RationalCurves.Weights
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
  {T U : Type*} [AddCommGroup T] [Module R T] [AddCommGroup U] [Module S U]
  {k r : ℕ} (b : Basis (Fin r) R T) (c : Basis (Fin r) S U)

def restrictSym (n : ℕ) : symPower R T n →ₛₗ[σ] symPower S U n where
  toFun x := (symEquiv c n).symm ⟨MvPolynomial.map σ (symEquiv b n x).val, by
    intro d hd
    apply (symEquiv b n x).property
    exact fun h => hd (by rw [coeff_map, h, map_zero])⟩
  map_add' x y := by
    rw [← map_add]
    apply congrArg (symEquiv c n).symm
    apply Subtype.ext
    rw [map_add]
    exact map_add (MvPolynomial.map σ) _ _
  map_smul' a x := by
    rw [← map_smul]
    apply congrArg (symEquiv c n).symm
    apply Subtype.ext
    rw [map_smul]
    change MvPolynomial.map σ (a • (symEquiv b n x).val) =
      σ a • MvPolynomial.map σ (symEquiv b n x).val
    rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]

theorem restrictSym_val (n : ℕ) (x : symPower R T n) :
    (symEquiv c n (restrictSym σ b c n x)).val =
      MvPolynomial.map σ (symEquiv b n x).val := by
  unfold restrictSym
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]

theorem restrictSym_block (q : Fin k) (n : ℕ) (x : symPower R T n) :
    inBlock c q n (restrictSym σ b c n x) = MvPolynomial.map σ (inBlock b q n x) := by
  change rename (Prod.mk q) (symEquiv c n (restrictSym σ b c n x)).val =
    MvPolynomial.map σ (rename (Prod.mk q) (symEquiv b n x).val)
  rw [restrictSym_val, map_rename]

variable [NeZero k] (W : Weights k) (m : ℕ)

def tensorRestrict :
    W.polynomialBundleFibre m R T →ₛₗ[σ] W.polynomialBundleFibre m S U :=
  (W.tensorEquiv m c).symm.toLinearMap.comp
    ((W.restrictPolynomial σ m r).comp (W.tensorEquiv m b).toLinearMap)

theorem tensorRestrict_val (v : W.polynomialBundleFibre m R T) :
    (W.tensorEquiv m c (W.tensorRestrict σ b c m v)).val =
      MvPolynomial.map σ (W.tensorEquiv m b v).val := by
  simp only [tensorRestrict, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem tensorRestrict_independent (b' : Basis (Fin r) R T) (c' : Basis (Fin r) S U)
    (f : T →ₛₗ[σ] U) (h : ∀ i, f (b i) = c i) (h' : ∀ i, f (b' i) = c' i) :
    W.tensorRestrict σ b c m = W.tensorRestrict σ b' c' m := by
  have hm : c.toMatrix c' = σ.mapMatrix (b.toMatrix b') := by
    ext i j
    rw [Basis.toMatrix_apply, ← h']
    exact restrict_repr σ b c f h _ _
  apply LinearMap.ext
  intro v
  apply (W.tensorEquiv m c').injective
  apply Subtype.ext
  rw [tensorRestrict_val, tensor_change b b', tensor_change c c', pull_val, pull_val,
    tensorRestrict_val, restrict_substitution, hm]

theorem tensorRestrict_pure (d : W.Multi m) (v : ∀ q, ↥(symPower R T (d.val q))) :
    W.tensorRestrict σ b c m
      (DirectSum.lof R (W.Multi m) (fun a => ⨂[R] q : Fin k, ↥(symPower R T (a.val q)))
        d (tprod R v)) =
      DirectSum.lof S (W.Multi m) (fun a => ⨂[S] q : Fin k, ↥(symPower S U (a.val q)))
        d (tprod S (fun q => restrictSym σ b c (d.val q) (v q))) := by
  apply (W.tensorEquiv m c).injective
  apply Subtype.ext
  rw [tensorRestrict_val]
  have h (x : W.polynomialBundleFibre m R T) :
      (W.tensorEquiv m b x).val = W.multiplyBlocks b m x :=
    LinearMap.congr_fun (W.tensor_multiply b m) x
  have h' (x : W.polynomialBundleFibre m S U) :
      (W.tensorEquiv m c x).val = W.multiplyBlocks c m x :=
    LinearMap.congr_fun (W.tensor_multiply c m) x
  rw [h, h', multiplyBlocks_apply, multiplyBlocks_apply, map_prod]
  exact Finset.prod_congr rfl (fun q _ => (restrictSym_block σ b c q _ _).symm)

end
end RationalCurves.Weights
