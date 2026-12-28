import RationalCurves.ExteriorFrames

/-!
# Frame-independent isomorphism of determinant lines for free modules

The right hand side is the actual tensor product of c copies of the dual
of the top wedge. The zeroth power is included.
-/

open Module PiTensorProduct exteriorPower
open scoped Classical TensorProduct
namespace RationalCurves.Weights
noncomputable section

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T] {r : ℕ}

def dualTop (b : Basis (Fin r) R T) : Dual R (⋀[R]^r T) ≃ₗ[R] R :=
  (topFrame b).symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)

theorem dualTop_apply (b : Basis (Fin r) R T) (f : Dual R (⋀[R]^r T)) :
    dualTop b f = f (ιMulti R r b) := by
  change f ((1 : R) • ιMulti R r b) = _
  rw [one_smul]

theorem dualTop_change (b c : Basis (Fin r) R T) (f : Dual R (⋀[R]^r T)) :
    dualTop c f = (b.toMatrix c).det * dualTop b f := by
  have h : ιMulti R r c = (b.toMatrix c).det • ιMulti R r b := by
    apply (topFrame b).injective
    rw [map_smul, topFrame_apply, topFrame_apply, Basis.toMatrix_self, Matrix.det_one,
      smul_eq_mul, mul_one]
  rw [dualTop_apply, h, map_smul, smul_eq_mul, dualTop_apply]

def multiplyScalars (R : Type*) [CommRing R] (n : ℕ) :
    (⨂[R] _ : Fin n, R) ≃ₗ[R] R := by
  let f : (⨂[R] _ : Fin n, R) →ₗ[R] R :=
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin n) R)
  let g : R →ₗ[R] (⨂[R] _ : Fin n, R) :=
    (LinearMap.id (R := R) (M := R)).smulRight (tprod R (fun _ : Fin n => (1 : R)))
  have hf (x : Fin n → R) : f (tprod R x) = ∏ i, x i := by
    unfold f
    rw [PiTensorProduct.lift.tprod]
    rfl
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext
    intro a
    change f (a • tprod R (fun _ : Fin n => (1 : R))) = a
    rw [map_smul, hf, Finset.prod_const_one, smul_eq_mul, mul_one]
  · apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change f (tprod R x) • tprod R (fun _ : Fin n => (1 : R)) = tprod R x
    rw [hf, ← MultilinearMap.map_smul_univ]
    simp

def dualPowerFrame (b : Basis (Fin r) R T) (n : ℕ) :
    (⨂[R] _ : Fin n, Dual R (⋀[R]^r T)) ≃ₗ[R] R :=
  (PiTensorProduct.congr (fun _ : Fin n => dualTop b)).trans (multiplyScalars R n)

theorem dualPowerFrame_apply (b : Basis (Fin r) R T) (n : ℕ)
    (f : Fin n → Dual R (⋀[R]^r T)) :
    dualPowerFrame b n (tprod R f) = ∏ i, dualTop b (f i) := by
  rw [dualPowerFrame, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod]
  change PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin n) R)
    (tprod R (fun i => dualTop b (f i))) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

theorem dualPowerFrame_change (b c : Basis (Fin r) R T) (n : ℕ)
    (x : ⨂[R] _ : Fin n, Dual R (⋀[R]^r T)) :
    dualPowerFrame c n x = (b.toMatrix c).det ^ n * dualPowerFrame b n x := by
  have h : (dualPowerFrame c n).toLinearMap =
      (b.toMatrix c).det ^ n • (dualPowerFrame b n).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro u
    change dualPowerFrame c n (tprod R u) = (b.toMatrix c).det ^ n * dualPowerFrame b n (tprod R u)
    simp only [dualPowerFrame_apply, dualTop_change b c, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact LinearMap.congr_fun h x

theorem same_line_transition {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (e e' : M ≃ₗ[R] R) (f f' : N ≃ₗ[R] R)
    (a : R) (he : ∀ v, e' v = a * e v) (hf : ∀ w, f' w = a * f w) :
    e.trans f.symm = e'.trans f'.symm := by
  apply LinearEquiv.ext
  intro x
  apply f'.injective
  rw [hf, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, he]

variable {k : ℕ} [NeZero k] [NeZero r] (W : Weights k) (m : ℕ)

def determinantLine (b : Basis (Fin r) R T) :
    (⋀[R]^(W.count r m) (W.polynomialBundleFibre m R T)) ≃ₗ[R]
      (⨂[R] _ : Fin (W.exponent r m), Dual R (⋀[R]^r T)) :=
  (W.tensorTopFrame b m).trans (dualPowerFrame b (W.exponent r m)).symm

theorem determinantLine_independent (b c : Basis (Fin r) R T) :
    W.determinantLine m b = W.determinantLine m c :=
  same_line_transition (W.tensorTopFrame b m) (W.tensorTopFrame c m)
    (dualPowerFrame b (W.exponent r m)) (dualPowerFrame c (W.exponent r m))
    ((b.toMatrix c).det ^ W.exponent r m) (W.tensorTopFrame_change b m c)
    (dualPowerFrame_change b c (W.exponent r m))

end
end RationalCurves.Weights
