import Negativity.ProjectiveOverlapAffineMap

/-! Direct affine-chart construction of the second projective-line chart.
This can be used with source-open gluing without referring to
`Proj.fromOfGlobalSections`. -/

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

/-- Evaluation of degree-zero homogeneous fractions at either coordinate,
provided that coordinate maps to a unit. -/
def awayCoordinateEvalAt {k R : Type u} [Field k] [CommRing R]
    (i : Fin 2) (f : MvPolynomial (Fin 2) k →+* R) (v : R)
    (hv : f (MvPolynomial.X i) * v = 1) :
    HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X i) →+* R :=
  (Localization.awayLift f (MvPolynomial.X i)
    (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)).comp
      (algebraMap _ (Localization.Away (MvPolynomial.X i :
        MvPolynomial (Fin 2) k)))

theorem awayCoordinateEvalAt_mk {k R : Type u} [Field k] [CommRing R]
    (i : Fin 2) (f : MvPolynomial (Fin 2) k →+* R) (v : R)
    (hv : f (MvPolynomial.X i) * v = 1)
    (n : ℕ) (p : MvPolynomial (Fin 2) k) (hp : p ∈ standardGrading k (n • 1)) :
    awayCoordinateEvalAt i f v hv
      (HomogeneousLocalization.Away.mk (standardGrading k) (X_mem_one i) n p hp) =
      f p * v ^ n := by
  simp only [awayCoordinateEvalAt, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  exact Localization.awayLift_mk f (MvPolynomial.X i) p v hv n

/-- The direct affine-chart map `[b:1] : X → D₊(X₁) → P¹`. -/
def secondAffineChartMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    X ⟶ projectiveLine k := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  let ev : HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 1) →+* Γ(X, ⊤) :=
    awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)
  exact X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫
    (Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 1)
      (X_mem_one 1) (by decide)).inv ≫
    (Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)).ι

end Negativity
