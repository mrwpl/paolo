import Negativity.ProjectiveTwoOpenGluing

/-! Base-field compatibility for the direct projective affine charts. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

theorem awayCoordinateEval_fromZero {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)).comp
      (HomogeneousLocalization.fromZeroRingHom (standardGrading k)
        (.powers (MvPolynomial.X 0))) =
      φ.comp (degreeZeroRingEquiv k).symm.toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨r, rfl⟩ := (degreeZeroRingEquiv k).surjective z
  simp only [RingHom.comp_apply]
  have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      standardGrading k 1 := by
    rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
  have hz : (HomogeneousLocalization.fromZeroRingHom (standardGrading k)
      (.powers (MvPolynomial.X 0))) (degreeZeroRingEquiv k r) =
      HomogeneousLocalization.Away.mk (standardGrading k) hX 0
        (degreeZeroRingEquiv k r) (by simpa using (degreeZeroRingEquiv k r).2) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.fromZeroRingHom,
      HomogeneousLocalization.Away.val_mk]
    rfl
  rw [hz, awayCoordinateEval_mk]
  simp only [one_pow, mul_one]
  have hC : ((degreeZeroRingEquiv k r :
      (MvPolynomial.homogeneousSubmodule (Fin 2) k) 0) :
        MvPolynomial (Fin 2) k) = MvPolynomial.C r := rfl
  rw [hC]
  simp [chartCoordinateMap]

theorem awayCoordinateEvalAt_second_fromZero {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)).comp
      (HomogeneousLocalization.fromZeroRingHom (standardGrading k)
        (.powers (MvPolynomial.X 1))) =
      φ.comp (degreeZeroRingEquiv k).symm.toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨r, rfl⟩ := (degreeZeroRingEquiv k).surjective z
  simp only [RingHom.comp_apply]
  have hX : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      standardGrading k 1 := by
    rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
  have hz : (HomogeneousLocalization.fromZeroRingHom (standardGrading k)
      (.powers (MvPolynomial.X 1))) (degreeZeroRingEquiv k r) =
      HomogeneousLocalization.Away.mk (standardGrading k) hX 0
        (degreeZeroRingEquiv k r) (by simpa using (degreeZeroRingEquiv k r).2) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.fromZeroRingHom,
      HomogeneousLocalization.Away.val_mk]
    rfl
  rw [hz, awayCoordinateEvalAt_mk]
  simp only [one_pow, mul_one]
  have hC : ((degreeZeroRingEquiv k r :
      (MvPolynomial.homogeneousSubmodule (Fin 2) k) 0) :
        MvPolynomial (Fin 2) k) = MvPolynomial.C r := rfl
  rw [hC]
  simp [reverseChartCoordinateMap]

end Negativity
