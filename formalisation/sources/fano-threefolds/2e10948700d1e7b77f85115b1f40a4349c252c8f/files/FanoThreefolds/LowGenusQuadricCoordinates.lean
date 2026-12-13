import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial

namespace FanoThreefolds.PanelE.QuadricFactorial

variable {k ι τ : Type*} [Field k] [Fintype ι] [Fintype τ]

/-- The homogeneous equation of a linear functional on the affine coordinates. -/
noncomputable def linearPolynomial (l : (ι → k) →ₗ[k] k) : MvPolynomial ι k := by
  classical
  exact ∑ i, C (l (Pi.single i 1)) * X i

theorem linearPolynomial_homogeneous (l : (ι → k) →ₗ[k] k) :
    (linearPolynomial l).IsHomogeneous 1 := by
  classical
  exact IsHomogeneous.sum Finset.univ _ 1 fun i _ => (isHomogeneous_X k i).C_mul _

@[simp] theorem eval_linearPolynomial (l : (ι → k) →ₗ[k] k) (x : ι → k) :
    eval x (linearPolynomial l) = l x := by
  classical
  have expand : ∑ i, x i • (Pi.single i 1 : ι → k) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  calc
    _ = ∑ i, l (Pi.single i 1) * x i := by simp [linearPolynomial]
    _ = l (∑ i, x i • (Pi.single i 1 : ι → k)) := by
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = l x := congrArg l expand

noncomputable def coordinateSubstitution (e : (τ → k) →ₗ[k] (ι → k)) :
    MvPolynomial ι k →ₐ[k] MvPolynomial τ k :=
  aeval (fun i => linearPolynomial ((LinearMap.proj i).comp e))

theorem coordinateSubstitution_homogeneous (e : (τ → k) →ₗ[k] (ι → k)) {d : ℕ}
    {P : MvPolynomial ι k} (h : P.IsHomogeneous d) : ((coordinateSubstitution e) P).IsHomogeneous d := by
  change (eval₂ C (fun i => linearPolynomial ((LinearMap.proj i).comp e)) P).IsHomogeneous d
  simpa only [one_mul] using h.eval₂ (C : k →+* MvPolynomial τ k)
    (fun i => linearPolynomial ((LinearMap.proj i).comp e))
    (fun r => isHomogeneous_C τ r) (fun _ => linearPolynomial_homogeneous _)

@[simp] theorem eval_coordinateSubstitution (e : (τ → k) →ₗ[k] (ι → k))
    (P : MvPolynomial ι k) (x : τ → k) : eval x (coordinateSubstitution e P) = eval (e x) P := by
  change eval x (eval₂ C (fun i => linearPolynomial ((LinearMap.proj i).comp e)) P) = _
  rw [← eval_assoc]
  have same : eval x ∘ (fun i => linearPolynomial ((LinearMap.proj i).comp e)) = e x := by
    ext i
    exact eval_linearPolynomial _ _
  rw [same]

/-- A change of original-field linear coordinates gives an automorphism of the
actual polynomial rings and preserves each homogeneous piece. -/
noncomputable def coordinateEquivalence [Infinite k] (e : (τ → k) ≃ₗ[k] (ι → k)) :
    MvPolynomial ι k ≃ₐ[k] MvPolynomial τ k := by
  refine AlgEquiv.ofAlgHom (coordinateSubstitution e.toLinearMap)
    (coordinateSubstitution e.symm.toLinearMap) ?_ ?_
  · apply AlgHom.ext
    intro P
    apply MvPolynomial.funext
    intro x
    change eval x (coordinateSubstitution e.toLinearMap (coordinateSubstitution e.symm.toLinearMap P)) = _
    simp only [eval_coordinateSubstitution, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] <;> rfl
  · apply AlgHom.ext
    intro P
    apply MvPolynomial.funext
    intro x
    change eval x (coordinateSubstitution e.symm.toLinearMap (coordinateSubstitution e.toLinearMap P)) = _
    simp only [eval_coordinateSubstitution, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] <;> rfl

@[simp] theorem coordinateEquivalence_apply [Infinite k] (e : (τ → k) ≃ₗ[k] (ι → k))
    (P : MvPolynomial ι k) : coordinateEquivalence e P = coordinateSubstitution e.toLinearMap P := rfl

end FanoThreefolds.PanelE.QuadricFactorial
