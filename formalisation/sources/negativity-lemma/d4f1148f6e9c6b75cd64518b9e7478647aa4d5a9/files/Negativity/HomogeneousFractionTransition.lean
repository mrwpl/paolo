import Negativity.ProjectiveChartTransition

/-! Evaluation of degree-zero homogeneous fractions in the two projective
charts. The equalities here are the algebraic core of chart-morphism gluing. -/

noncomputable section


open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem Xzero_mem_one {k : Type u} [Field k] :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨0, rfl⟩

def awayCoordinateEval {k R : Type u} [Field k] [CommRing R]
    (f : MvPolynomial (Fin 2) k →+* R) (v : R)
    (hv : f (MvPolynomial.X 0) * v = 1) :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0) →+* R :=
  (Localization.awayLift f (MvPolynomial.X 0)
    (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)).comp
      (algebraMap _ (Localization.Away (MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) k)))

theorem awayCoordinateEval_mk {k R : Type u} [Field k] [CommRing R]
    (f : MvPolynomial (Fin 2) k →+* R) (v : R)
    (hv : f (MvPolynomial.X 0) * v = 1)
    (n : ℕ) (p : MvPolynomial (Fin 2) k) (hp : p ∈ standardGrading k (n • 1)) :
    awayCoordinateEval f v hv
      (HomogeneousLocalization.Away.mk (standardGrading k) Xzero_mem_one n p hp) =
      f p * v ^ n := by
  simp only [awayCoordinateEval, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  exact Localization.awayLift_mk f (MvPolynomial.X 0) p v hv n

/-- When `a*b=1`, the two coordinate evaluations induce the same map on
the degree-zero localization at `X₀`. This is the algebraic content of the
projective chart transition. -/
theorem awayCoordinateEval_first_eq_second {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp) =
      awayCoordinateEval (reverseChartCoordinateMap X φ b) a
        (by simpa [mul_comm] using hab) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (standardGrading k) Xzero_mem_one z
  rw [awayCoordinateEval_mk, awayCoordinateEval_mk]
  have hp' : p.IsHomogeneous n := by simpa [standardGrading] using hp
  rw [reverseChartCoordinateMap_eq_scaled_on_homogeneous X φ a b hab hp']
  simp only [one_pow, mul_one]
  calc
    chartCoordinateMap X φ a p = (b * a) ^ n * chartCoordinateMap X φ a p := by
      rw [mul_comm b a, hab, one_pow, one_mul]
    _ = (b ^ n * chartCoordinateMap X φ a p) * a ^ n := by
      rw [mul_pow]
      ring


end Negativity
