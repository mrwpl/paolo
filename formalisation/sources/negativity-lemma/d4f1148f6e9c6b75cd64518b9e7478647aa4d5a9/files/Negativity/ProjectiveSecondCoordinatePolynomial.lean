import Negativity.ProjectiveCoordinatePolynomial

/-! The other standard affine chart of the projective line is also `Spec k[T]`. -/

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

def secondProjectiveCoordinateEval (k : Type u) [Field k] :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1) →+*
      Polynomial k :=
  awayCoordinateEvalAt 1
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => if i = 1 then 1 else Polynomial.X)) 1 (by simp)

def secondProjectiveCoordinate (k : Type u) [Field k] :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1) :=
  HomogeneousLocalization.Away.mk (standardGrading k) (X_mem_one (k := k) 1)
    1 (MvPolynomial.X 0) (by simpa using X_mem_one (k := k) 0)

theorem secondProjectiveCoordinateEval_X (k : Type u) [Field k] :
    secondProjectiveCoordinateEval k (secondProjectiveCoordinate k) = Polynomial.X := by
  unfold secondProjectiveCoordinateEval secondProjectiveCoordinate
  rw [awayCoordinateEvalAt_mk]
  simp

def secondProjectiveConstant (k : Type u) [Field k] (r : k) :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1) :=
  HomogeneousLocalization.Away.mk (standardGrading k) (X_mem_one (k := k) 1)
    0 (MvPolynomial.C r) (by simp)

theorem secondProjectiveCoordinateEval_C (k : Type u) [Field k] (r : k) :
    secondProjectiveCoordinateEval k (secondProjectiveConstant k r) = Polynomial.C r := by
  unfold secondProjectiveCoordinateEval secondProjectiveConstant
  rw [awayCoordinateEvalAt_mk]
  simp

theorem secondProjectiveCoordinateEval_surjective (k : Type u) [Field k] :
    Function.Surjective (secondProjectiveCoordinateEval k) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
  | monomial n r =>
      refine ⟨secondProjectiveConstant k r * secondProjectiveCoordinate k ^ n, ?_⟩
      simp [secondProjectiveCoordinateEval_C, secondProjectiveCoordinateEval_X,
        Polynomial.C_mul_X_pow_eq_monomial]

theorem homogeneous_eval_X_one_eq_zero {k : Type u} [Field k]
    {n : ℕ} {p : MvPolynomial (Fin 2) k} (hp : p.IsHomogeneous n)
    (h : MvPolynomial.eval₂ Polynomial.C
      (fun i : Fin 2 => if i = 1 then 1 else Polynomial.X) p = 0) :
    p = 0 := by
  have heval : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial k)] p = 0 := by
    rw [MvPolynomial.aeval_def]
    convert h using 1
    congr 1
    funext i
    fin_cases i <;> simp
  have hh := Polynomial.homogenize_eq_of_isHomogeneous hp heval
  simpa using hh.symm

theorem secondProjectiveCoordinateEval_injective (k : Type u) [Field k] :
    Function.Injective (secondProjectiveCoordinateEval k) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro z hz
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (standardGrading k)
      (X_mem_one (k := k) 1) z
  rw [secondProjectiveCoordinateEval, awayCoordinateEvalAt_mk] at hz
  simp only [one_pow, mul_one] at hz
  have hp' : p.IsHomogeneous n := by simpa [standardGrading] using hp
  have hp0 := homogeneous_eval_X_one_eq_zero hp' hz
  subst p
  unfold HomogeneousLocalization.Away.mk
  exact HomogeneousLocalization.mk_eq_zero_of_num _ (by simp)

def secondProjectiveCoordinateRingEquiv (k : Type u) [Field k] :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1) ≃+*
      Polynomial k :=
  RingEquiv.ofBijective (secondProjectiveCoordinateEval k)
    ⟨secondProjectiveCoordinateEval_injective k,
      secondProjectiveCoordinateEval_surjective k⟩

theorem secondProjectiveChartRing_krullDim (k : Type u) [Field k] :
    ringKrullDim (HomogeneousLocalization.Away (standardGrading k)
      (MvPolynomial.X 1)) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (secondProjectiveCoordinateRingEquiv k),
    Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  simp

end Negativity
