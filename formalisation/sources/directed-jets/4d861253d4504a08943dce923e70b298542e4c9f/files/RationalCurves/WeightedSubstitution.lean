import RationalCurves.WeightedPolynomialBasis
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Determinant

/-!
# Simultaneous linear substitution in all blocks

Version 13, lines 85–89. Precomposition reverses products. Hence it is
precomposition by the *inverse* that will give a left action.
-/

open MvPolynomial Matrix

namespace RationalCurves.Weights
noncomputable section
variable {k r : ℕ} {R : Type*} [CommRing R]

def linearForm (A : Matrix (Fin r) (Fin r) R) (x : Index k r) :
    MvPolynomial (Index k r) R :=
  ∑ j : Fin r, C (A x.2 j) * X (x.1, j)

def substitute (k : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    MvPolynomial (Index k r) R →ₐ[R] MvPolynomial (Index k r) R :=
  aeval (linearForm A)

theorem substitute_X (A : Matrix (Fin r) (Fin r) R) (x : Index k r) :
    substitute k A (X x) = linearForm A x := aeval_X _ _

theorem substitute_C (A : Matrix (Fin r) (Fin r) R) (a : R) :
    substitute k A (C a) = C a := aeval_C _ _

theorem substitute_comp (A B : Matrix (Fin r) (Fin r) R) :
    substitute k (A * B) = (substitute k B).comp (substitute k A) := by
  apply MvPolynomial.algHom_ext
  intro x
  simp only [AlgHom.comp_apply, substitute_X, linearForm, Matrix.mul_apply, map_sum,
    map_mul, substitute_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem substitute_one :
    substitute k (1 : Matrix (Fin r) (Fin r) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨q,i⟩
  simp [substitute_X, linearForm, Matrix.one_apply, ite_mul]

variable [NeZero k] (W : Weights k)

theorem form_weight (A : Matrix (Fin r) (Fin r) R) (x : Index k r) :
    IsWeightedHomogeneous (W.block r) (linearForm A x) (W.block r x) :=
  IsWeightedHomogeneous.sum _ _ _ fun j _ =>
    (isWeightedHomogeneous_X R (W.block r) (x.1,j)).C_mul _

theorem substitute_preserves (m : ℕ) (A : Matrix (Fin r) (Fin r) R)
    (p : MvPolynomial (Index k r) R) (h : p ∈ W.space R r m) :
    substitute k A p ∈ W.space R r m := by
  change IsWeightedHomogeneous (W.block r) p m at h
  change IsWeightedHomogeneous (W.block r) _ m
  refine IsWeightedHomogeneous.induction_on
    (motive := fun f _ => IsWeightedHomogeneous (W.block r) (substitute k A f) m) ?_ ?_ ?_ h
  · rw [map_zero]
    exact isWeightedHomogeneous_zero _ _ _
  · intro f g _ _ hf hg
    rw [map_add]
    exact hf.add hg
  · intro d a hd
    rw [substitute, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have prod := IsWeightedHomogeneous.prod Finset.univ
      (fun x => linearForm A x ^ d x) (fun x => d x • W.block r x)
      (fun x _ => (W.form_weight A x).pow (d x))
    rw [Finsupp.weight_eq_sum] at hd
    rw [hd] at prod
    exact prod.C_mul a

/-- The actual linear operator on the weight-m polynomial module. -/
def pull (m : ℕ) (A : Matrix (Fin r) (Fin r) R) : Module.End R (W.space R r m) :=
  (substitute k A).toLinearMap.restrict (W.substitute_preserves m A)

theorem pull_val (m : ℕ) (A : Matrix (Fin r) (Fin r) R) (p : W.space R r m) :
    (W.pull m A p).val = substitute k A p.val := rfl

theorem pull_mul (m : ℕ) (A B : Matrix (Fin r) (Fin r) R) :
    W.pull m (A * B) = (W.pull m B).comp (W.pull m A) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [W.pull_val, substitute_comp]
  rfl

theorem pull_one (m : ℕ) :
    W.pull m (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [W.pull_val, substitute_one]
  rfl

/-- The determinant character before replacing a matrix by its inverse. -/
def character (m : ℕ) (r : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin r) (Fin r) R →* R where
  toFun A := LinearMap.det (W.pull m A)
  map_one' := by rw [W.pull_one, map_one]
  map_mul' A B := by rw [W.pull_mul, LinearMap.det_comp, mul_comm]

end
end RationalCurves.Weights
