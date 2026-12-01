import Negativity.ProjectiveTwoAffineCharts

/-! Degree-zero localization at `X₀ X₁`, the common affine chart of the
two standard charts of `P¹`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

private theorem product_mem_two {k : Type u} [Field k] :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈
      standardGrading k 2 := by
  convert SetLike.mul_mem_graded (X_mem_one (k := k) 0) (X_mem_one (k := k) 1) using 1

/-- Evaluate a homogeneous fraction with denominator a power of `X₀X₁`
after its image has become a unit. -/
def productAwayEval {k R : Type u} [Field k] [CommRing R]
    (f : MvPolynomial (Fin 2) k →+* R) (v : R)
    (hv : f (MvPolynomial.X 0 * MvPolynomial.X 1) * v = 1) :
    HomogeneousLocalization.Away (standardGrading k)
      (MvPolynomial.X 0 * MvPolynomial.X 1) →+* R :=
  (Localization.awayLift f (MvPolynomial.X 0 * MvPolynomial.X 1)
    (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)).comp
      (algebraMap _ (Localization.Away
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)))

theorem productAwayEval_mk {k R : Type u} [Field k] [CommRing R]
    (f : MvPolynomial (Fin 2) k →+* R) (v : R)
    (hv : f (MvPolynomial.X 0 * MvPolynomial.X 1) * v = 1)
    (n : ℕ) (p : MvPolynomial (Fin 2) k) (hp : p ∈ standardGrading k (n • 2)) :
    productAwayEval f v hv
      (HomogeneousLocalization.Away.mk (standardGrading k) product_mem_two n p hp) =
      f p * v ^ n := by
  simp only [productAwayEval, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  exact Localization.awayLift_mk f
    (MvPolynomial.X 0 * MvPolynomial.X 1) p v hv n

/-- The two coordinate evaluations on the common product chart agree when
`a*b=1`. -/
theorem productAwayEval_first_eq_second {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    productAwayEval (chartCoordinateMap X φ a) b (by simpa using hab) =
      productAwayEval (reverseChartCoordinateMap X φ b) a
        (by simpa [mul_comm] using hab) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (standardGrading k) product_mem_two z
  rw [productAwayEval_mk, productAwayEval_mk]
  have hp' : p.IsHomogeneous (n • 2) := by simpa [standardGrading] using hp
  rw [reverseChartCoordinateMap_eq_scaled_on_homogeneous X φ a b hab hp']
  have hpow : b ^ n * a ^ n = 1 := by
    rw [← mul_pow, mul_comm b a, hab, one_pow]
  have hn : n • (2 : ℕ) = n + n := by simp [Nat.mul_two]
  calc
    chartCoordinateMap X φ a p * b ^ n =
        chartCoordinateMap X φ a p * b ^ n * (b ^ n * a ^ n) := by
          rw [hpow, mul_one]
    _ = (b ^ (n • 2) * chartCoordinateMap X φ a p) * a ^ n := by
      rw [hn, pow_add]
      ring

/-- Restricting the `[1:a]` evaluation from `D₊(X₀)` to
`D₊(X₀X₁)` agrees with evaluation there using the inverse `b` of `a`. -/
theorem productAwayEval_comp_first_awayMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    (productAwayEval (chartCoordinateMap X φ a) b (by simpa using hab)).comp
      (HomogeneousLocalization.awayMap (standardGrading k)
        (X_mem_one (k := k) 1) rfl :
          HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0) →+*
            HomogeneousLocalization.Away (standardGrading k)
              (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (standardGrading k) (X_mem_one (k := k) 0) z
  simp only [RingHom.comp_apply]
  rw [HomogeneousLocalization.awayMap_mk]
  rw [productAwayEval_mk, awayCoordinateEval_mk]
  simp only [map_mul, map_pow, chartCoordinateMap_X_one, one_pow, mul_one]
  calc
    chartCoordinateMap X φ a p * a ^ n * b ^ n =
        chartCoordinateMap X φ a p * (a * b) ^ n := by rw [mul_pow]; ring
    _ = chartCoordinateMap X φ a p := by rw [hab, one_pow, mul_one]

/-- The analogous restriction formula for the `[b:1]` chart. -/
theorem productAwayEval_comp_second_awayMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    (productAwayEval (reverseChartCoordinateMap X φ b) a
      (by simpa [mul_comm] using hab)).comp
      (HomogeneousLocalization.awayMap (standardGrading k)
        (X_mem_one (k := k) 0) (mul_comm _ _) :
          HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1) →+*
            HomogeneousLocalization.Away (standardGrading k)
              (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (standardGrading k)
      (X_mem_one (k := k) 1) z
  simp only [RingHom.comp_apply]
  rw [HomogeneousLocalization.awayMap_mk]
  rw [productAwayEval_mk, awayCoordinateEvalAt_mk]
  simp only [map_mul, map_pow, reverseChartCoordinateMap_X_zero, one_pow, mul_one]
  calc
    reverseChartCoordinateMap X φ b p * b ^ n * a ^ n =
        reverseChartCoordinateMap X φ b p * (b * a) ^ n := by rw [mul_pow]; ring
    _ = reverseChartCoordinateMap X φ b p := by
      rw [mul_comm b a, hab, one_pow, mul_one]

end Negativity
