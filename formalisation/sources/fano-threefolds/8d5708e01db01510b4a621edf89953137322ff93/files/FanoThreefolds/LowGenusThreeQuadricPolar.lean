import FanoThreefolds.PanelELowRankQuadrics
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial
open scoped Pointwise

namespace FanoThreefolds.PanelE.LowGenus

private theorem eval_coordinateDerivative {k ι : Type*} [Field k] [DecidableEq ι]
    (v : ι → k) (i j : ι) :
    eval v (pderiv i (X j : MvPolynomial ι k)) = (Pi.single i (1 : k) : ι → k) j := by
  by_cases h : j = i
  · subst j
    simp
  · rw [pderiv_X_of_ne h, map_zero, Pi.single_eq_of_ne h]

private theorem polar_variable_product {k ι : Type*} [Field k] [DecidableEq ι]
    (v : ι → k) (i a b : ι) :
    eval (v + Pi.single i 1) (X a * X b) - eval v (X a * X b) -
      eval (Pi.single i 1) (X a * X b) = eval v (pderiv i (X a * X b)) := by
  simp only [pderiv_mul, map_add, map_mul, eval_X, Pi.add_apply, eval_coordinateDerivative]
  ring

private theorem quadraticPolarCoordinate {k ι : Type*} [Field k] [DecidableEq ι]
    (F : MvPolynomial ι k) (hF : F.IsHomogeneous 2) (v : ι → k) (i : ι) :
    eval (v + Pi.single i 1) F - eval v F - eval (Pi.single i 1) F =
      eval v (pderiv i F) := by
  classical
  let vars : Set (MvPolynomial ι k) := Set.range X
  let ev (x : ι → k) : MvPolynomial ι k →ₗ[k] k :=
    (aeval x : MvPolynomial ι k →ₐ[k] k).toLinearMap
  let difference : MvPolynomial ι k →ₗ[k] k :=
    ev (v + Pi.single i 1) - ev v - ev (Pi.single i 1) - (ev v).comp (pderiv i).toLinearMap
  have gen : F ∈ Submodule.span k (vars * vars) := by
    have h : F ∈ homogeneousSubmodule ι k 2 := hF
    rw [← homogeneousSubmodule_one_pow, pow_two, homogeneousSubmodule_one_eq_span_X,
      Submodule.span_mul_span] at h
    exact h
  have vanishes : Submodule.span k (vars * vars) ≤ LinearMap.ker difference := by
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Set.mem_mul.mp hf
    exact sub_eq_zero.mpr (polar_variable_product v i a b)
  exact sub_eq_zero.mp (show difference F = 0 from vanishes gen)

private def fillZero {k : Type*} [Field k] {n : ℕ} (j : Fin (n+1)) :
    (Fin n → k) →ₗ[k] (Fin (n+1) → k) where
  toFun x := j.insertNth 0 x
  map_add' x y := by
    funext i
    rcases j.eq_self_or_eq_succAbove i with rfl | ⟨a,rfl⟩ <;> simp
  map_smul' r x := by
    funext i
    rcases j.eq_self_or_eq_succAbove i with rfl | ⟨a,rfl⟩ <;> simp

private def quotientCoordinates {k : Type*} [Field k] {n : ℕ} (j : Fin (n+1))
    (v : Fin (n+1) → k) : (Fin (n+1) → k) →ₗ[k] (Fin n → k) where
  toFun x a := x (j.succAbove a) - x j / v j * v (j.succAbove a)
  map_add' x y := by ext a; simp [add_div, add_mul] <;> ring
  map_smul' r x := by ext a; simp [smul_eq_mul, div_eq_mul_inv] <;> ring

/-- A nonzero affine singular direction of a homogeneous quadric in five
variables removes one variable over the same field. -/
theorem quadraticFactorsThroughFour {k : Type*} [Field k] [Infinite k]
    (F : MvPolynomial (Fin 5) k) (hF : F.IsHomogeneous 2) (nz : F ≠ 0)
    (v : Fin 5 → k) (j : Fin 5) (nonzero : v j ≠ 0)
    (zero : eval v F = 0) (der : ∀ i, eval v (pderiv i F) = 0) :
    ∃ p : (Fin 5 → k) →ₗ[k] (Fin 4 → k), Function.Surjective p ∧
      ∃ R : QuadraticForm k (Fin 4 → k), R ≠ 0 ∧ ∀ x, eval x F = R (p x) := by
  classical
  obtain ⟨Q,qe⟩ := quadraticForm_of_homogeneous_equation F hF
  have vr : Q v = 0 := (qe v).trans zero
  have parts (i : Fin 5) : Q.polarBilin v (Pi.single i 1) = 0 := by
    change Q (v + Pi.single i 1) - Q v - Q (Pi.single i 1) = 0
    simp only [qe]
    exact (quadraticPolarCoordinate F hF v i).trans (der i)
  have radical (x : Fin 5 → k) : QuadraticMap.polar Q v x = 0 := by
    have e : ∑ i, x i • (Pi.single i 1 : Fin 5 → k) = x := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    change Q.polarBilin v x = 0
    calc
      _ = Q.polarBilin v (∑ i, x i • (Pi.single i 1 : Fin 5 → k)) := congrArg _ e.symm
      _ = 0 := by simp [parts]
  let p := quotientCoordinates j v
  let h : (Fin 4 → k) →ₗ[k] (Fin 5 → k) := fillZero j
  have ph (x : Fin 4 → k) : p (h x) = x := by
    ext i
    simp [p,h,quotientCoordinates,fillZero]
  have splitAt (x : Fin 5 → k) : (x j / v j) • v + h (p x) = x := by
    ext i
    rcases j.eq_self_or_eq_succAbove i with rfl | ⟨a,rfl⟩
    · simp [h,fillZero,smul_eq_mul,nonzero]
    · simp [h,p,fillZero,quotientCoordinates,smul_eq_mul] <;> ring
  let R := Q.comp h
  have ev (x : Fin 5 → k) : eval x F = R (p x) := by
    change eval x F = Q (h (p x))
    calc
      _ = Q x := (qe x).symm
      _ = Q ((x j / v j) • v + h (p x)) := congrArg Q (splitAt x).symm
      _ = Q (h (p x)) := by
        rw [QuadraticMap.map_add Q ((x j / v j) • v) (h (p x)),
          Q.map_smul (x j / v j) v, QuadraticMap.polar_smul_left Q (x j / v j) v (h (p x)),
          vr, radical (h (p x))]
        simp
  have rn : R ≠ 0 := by
    intro z
    apply nz (hF.eq_zero_of_forall_eval_eq_zero ?_)
    intro x
    rw [ev, z]
    rfl
  exact ⟨p, fun x => ⟨h x, ph x⟩, R, rn, ev⟩

end FanoThreefolds.PanelE.LowGenus
