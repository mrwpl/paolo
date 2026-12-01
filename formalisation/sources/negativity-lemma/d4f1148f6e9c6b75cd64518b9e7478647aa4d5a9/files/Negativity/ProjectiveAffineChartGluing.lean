import Negativity.ProjectiveProductOverlap

/-! Equality of the direct first and second affine-chart morphisms to
`Proj k[X₀,X₁]` on the reciprocal-coordinate overlap. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

private theorem product_mem_two {k : Type u} [Field k] :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈
      standardGrading k 2 := by
  convert SetLike.mul_mem_graded (X_mem_one (k := k) 0) (X_mem_one (k := k) 1) using 1

/-- The common product-chart morphism associated to `[1:a]=[b:1]`. -/
def productAffineChartMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    X ⟶ projectiveLine k := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  let ev : HomogeneousLocalization.Away (standardGrading k)
      (MvPolynomial.X 0 * MvPolynomial.X 1) →+* Γ(X, ⊤) :=
    productAwayEval (chartCoordinateMap X φ a) b (by simpa using hab)
  exact X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫
    Proj.awayι (standardGrading k) (MvPolynomial.X 0 * MvPolynomial.X 1)
      product_mem_two (by decide)

theorem firstAffineChartMap_eq_product {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    firstOverlapAffineMap X φ a = productAffineChartMap X φ a b hab := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  change X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp))) ≫
      Proj.awayι (standardGrading k) (MvPolynomial.X 0)
        (X_mem_one (k := k) 0) (by decide) =
    X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (productAwayEval (chartCoordinateMap X φ a) b (by simpa using hab))) ≫
      Proj.awayι (standardGrading k) (MvPolynomial.X 0 * MvPolynomial.X 1)
        product_mem_two (by decide)
  rw [← productAwayEval_comp_first_awayMap X φ a b hab]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [Proj.SpecMap_awayMap_awayι]

theorem secondAffineChartMap_eq_product {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    secondAffineChartMap X φ b = productAffineChartMap X φ a b hab := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  change X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp))) ≫
      Proj.awayι (standardGrading k) (MvPolynomial.X 1)
        (X_mem_one (k := k) 1) (by decide) =
    X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (productAwayEval (chartCoordinateMap X φ a) b (by simpa using hab))) ≫
      Proj.awayι (standardGrading k) (MvPolynomial.X 0 * MvPolynomial.X 1)
        product_mem_two (by decide)
  rw [productAwayEval_first_eq_second X φ a b hab]
  rw [← productAwayEval_comp_second_awayMap X φ a b hab]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [Proj.SpecMap_awayMap_awayι]

/-- The two directly constructed affine-chart maps to the genuine projective
line agree on the reciprocal-coordinate overlap. -/
theorem firstAffineChartMap_eq_second {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    firstOverlapAffineMap X φ a = secondAffineChartMap X φ b :=
  (firstAffineChartMap_eq_product X φ a b hab).trans
    (secondAffineChartMap_eq_product X φ a b hab).symm

end Negativity
