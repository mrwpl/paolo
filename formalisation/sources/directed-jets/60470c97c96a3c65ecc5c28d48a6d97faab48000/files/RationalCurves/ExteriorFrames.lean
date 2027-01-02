import RationalCurves.TensorFrameChange
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The actual top exterior power in a frame

We verify its trivialization by the ordered basis, then compute the map
induced by changing the presentation of the weighted tensor module.
-/

open Module exteriorPower
open scoped Classical
namespace RationalCurves.Weights
noncomputable section

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  {r : ℕ} (b : Basis (Fin r) R T)

theorem top_generator :
    ((LinearMap.id (R := R) (M := R)).smulRight (ιMulti R r b)).comp
      (alternatingMapLinearEquiv b.det) = LinearMap.id := by
  apply exteriorPower.linearMap_ext
  refine Basis.ext_alternating b fun i h => ?_
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
  change ((((LinearMap.id (R := R) (M := R)).smulRight (ιMulti R r b)).comp
    (alternatingMapLinearEquiv b.det)).compAlternatingMap (ιMulti R r)) (b ∘ σ) =
      (LinearMap.id.compAlternatingMap (ιMulti R r)) (b ∘ σ)
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
    alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self, LinearMap.smulRight_apply, one_smul]

def topFrame : (⋀[R]^r T) ≃ₗ[R] R where
  toLinearMap := alternatingMapLinearEquiv b.det
  invFun a := a • ιMulti R r b
  left_inv x := LinearMap.congr_fun (top_generator b) x
  right_inv a := by
    change alternatingMapLinearEquiv b.det (a • ιMulti R r b) = _
    rw [map_smul, alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self, smul_eq_mul, mul_one]

theorem topFrame_apply (v : Fin r → T) :
    topFrame b (ιMulti R r v) = (b.toMatrix v).det :=
  alternatingMapLinearEquiv_apply_ιMulti b.det v

include b in
theorem top_map (f : T →ₗ[R] T) :
    exteriorPower.map r f = LinearMap.det f • LinearMap.id := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply (topFrame b).injective
  simp only [LinearMap.compAlternatingMap_apply, map_apply_ιMulti, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, topFrame_apply, smul_eq_mul]
  exact b.det_comp f v

def wedgeEquiv {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ) (e : T ≃ₗ[R] M) :
    (⋀[R]^n T) ≃ₗ[R] (⋀[R]^n M) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, exteriorPower.map_id])

theorem topFrame_change (c : Basis (Fin r) R T) (v : ⋀[R]^r T) :
    topFrame c v = (c.toMatrix b).det * topFrame b v := by
  have h := congrArg (alternatingMapLinearEquiv (N := R))
    (AlternatingMap.eq_smul_basis_det b c.det)
  rw [map_smul] at h
  exact LinearMap.congr_fun h v

theorem wedge_change {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ)
    (e f : T ≃ₗ[R] M) (l : (⋀[R]^n M) ≃ₗ[R] R) (a : R)
    (h : exteriorPower.map n (e.symm.trans f).toLinearMap = a • LinearMap.id)
    (v : ⋀[R]^n T) :
    (wedgeEquiv n f).trans l v = a * (wedgeEquiv n e).trans l v := by
  have hcomp : (e.symm.trans f).toLinearMap ∘ₗ e.toLinearMap = f.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp
  change l (exteriorPower.map n f.toLinearMap v) = a * l (exteriorPower.map n e.toLinearMap v)
  rw [← hcomp, exteriorPower.map_comp, h, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, smul_eq_mul]

variable {k : ℕ} [NeZero k] [NeZero r] (W : Weights k) (m : ℕ) (c : Basis (Fin r) R T)

def monomialFrame (R : Type*) [CommRing R] (r : ℕ) :
    Basis (Fin (W.count r m)) R (W.space R r m) :=
  (W.monomialBasis R r m).reindex (Fintype.equivFin _)

/-- Transition on the top wedge, computed directly on the polynomial module. -/
theorem tensor_top_map :
    exteriorPower.map (W.count r m)
      ((W.tensorEquiv m b).symm.trans (W.tensorEquiv m c)).toLinearMap =
        (b.toMatrix c).det ^ W.exponent r m • LinearMap.id := by
  rw [top_map (W.monomialFrame m R r), W.tensor_det]

/-- Use the additive inverses supplied by the action of the coefficient ring. -/
scoped instance fibreGroup :
    AddCommGroup (W.polynomialBundleFibre m R T) :=
  Module.addCommMonoidToAddCommGroup R

def tensorTopFrame :
    (⋀[R]^(W.count r m) (W.polynomialBundleFibre m R T)) ≃ₗ[R] R :=
  (wedgeEquiv (W.count r m) (W.tensorEquiv m b)).trans (topFrame (W.monomialFrame m R r))

theorem tensorTopFrame_change
    (v : ⋀[R]^(W.count r m) (W.polynomialBundleFibre m R T)) :
    W.tensorTopFrame c m v = (b.toMatrix c).det ^ W.exponent r m * W.tensorTopFrame b m v :=
  wedge_change (W.count r m) (W.tensorEquiv m b) (W.tensorEquiv m c)
    (topFrame (W.monomialFrame m R r)) _ (W.tensor_top_map b m c) v

end
end RationalCurves.Weights
