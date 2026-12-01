import Negativity.ProjectiveLineGeneric
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! The first standard projective affine-chart ring maps onto `k[T]`. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Evaluate `[X₀:X₁]` in the first projective chart at `[1:T]`. -/
def firstProjectiveCoordinateEval (k : Type u) [Field k] :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0) →+*
      Polynomial k :=
  awayCoordinateEval
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X)) 1 (by simp)

def firstProjectiveCoordinate (k : Type u) [Field k] :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0) :=
  HomogeneousLocalization.Away.mk (standardGrading k) (X_mem_one (k := k) 0)
    1 (MvPolynomial.X 1) (by simpa using X_mem_one (k := k) 1)

theorem firstProjectiveCoordinateEval_X (k : Type u) [Field k] :
    firstProjectiveCoordinateEval k (firstProjectiveCoordinate k) = Polynomial.X := by
  unfold firstProjectiveCoordinateEval firstProjectiveCoordinate
  rw [awayCoordinateEval_mk]
  simp

def firstProjectiveConstant (k : Type u) [Field k] (r : k) :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0) :=
  HomogeneousLocalization.Away.mk (standardGrading k) (X_mem_one (k := k) 0)
    0 (MvPolynomial.C r) (by simp)

theorem firstProjectiveCoordinateEval_C (k : Type u) [Field k] (r : k) :
    firstProjectiveCoordinateEval k (firstProjectiveConstant k r) = Polynomial.C r := by
  unfold firstProjectiveCoordinateEval firstProjectiveConstant
  rw [awayCoordinateEval_mk]
  simp

theorem firstProjectiveCoordinateEval_surjective (k : Type u) [Field k] :
    Function.Surjective (firstProjectiveCoordinateEval k) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
  | monomial n r =>
      refine ⟨firstProjectiveConstant k r * firstProjectiveCoordinate k ^ n, ?_⟩
      simp [firstProjectiveCoordinateEval_C, firstProjectiveCoordinateEval_X,
        Polynomial.C_mul_X_pow_eq_monomial]

/-- Dehomogenization at `X₀=1` is injective on each homogeneous piece;
the pinned homogenization theorem supplies the inverse after swapping the
two projective coordinates. -/
theorem homogeneous_eval_one_X_eq_zero {k : Type u} [Field k]
    {n : ℕ} {p : MvPolynomial (Fin 2) k} (hp : p.IsHomogeneous n)
    (h : MvPolynomial.eval₂ Polynomial.C
      (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X) p = 0) :
    p = 0 := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hs : (![Polynomial.X, (1 : Polynomial k)] ∘ σ) =
      (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X) := by
    funext i
    fin_cases i <;> simp [σ]
  have heval : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial k)]
      (MvPolynomial.rename σ p) = 0 := by
    rw [MvPolynomial.aeval_rename, hs]
    exact h
  have hhom : (MvPolynomial.rename σ p).IsHomogeneous n :=
    hp.rename_isHomogeneous
  have hh := Polynomial.homogenize_eq_of_isHomogeneous hhom heval
  simp only [Polynomial.homogenize_zero] at hh
  exact (MvPolynomial.rename_injective σ σ.injective) hh.symm

theorem firstProjectiveCoordinateEval_injective (k : Type u) [Field k] :
    Function.Injective (firstProjectiveCoordinateEval k) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro z hz
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (standardGrading k)
      (X_mem_one (k := k) 0) z
  rw [firstProjectiveCoordinateEval, awayCoordinateEval_mk] at hz
  simp only [one_pow, mul_one] at hz
  have hp' : p.IsHomogeneous n := by simpa [standardGrading] using hp
  have hp0 := homogeneous_eval_one_X_eq_zero hp' hz
  subst p
  unfold HomogeneousLocalization.Away.mk
  exact HomogeneousLocalization.mk_eq_zero_of_num _ (by simp)

/-- The first projective chart has the actual polynomial coordinate ring. -/
def firstProjectiveCoordinateRingEquiv (k : Type u) [Field k] :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0) ≃+*
      Polynomial k :=
  RingEquiv.ofBijective (firstProjectiveCoordinateEval k)
    ⟨firstProjectiveCoordinateEval_injective k,
      firstProjectiveCoordinateEval_surjective k⟩

/-- The actual affine coordinate ring of the first chart of the projective
line has Krull dimension one, over every field. -/
theorem firstProjectiveChartRing_krullDim (k : Type u) [Field k] :
    ringKrullDim (HomogeneousLocalization.Away (standardGrading k)
      (MvPolynomial.X 0)) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (firstProjectiveCoordinateRingEquiv k),
    Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  simp

end Negativity
