import Negativity.NormalCurveValuation

/-! A regular function on a scheme defines the genuine projective-line map
`[1:a]` by Mathlib's `Proj.fromOfGlobalSections` construction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

abbrev standardGrading (k : Type u) [Field k] :=
  MvPolynomial.homogeneousSubmodule (Fin 2) k

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

/-- The homogeneous coordinate evaluation for `[1:a]`. -/
def chartCoordinateMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    MvPolynomial (Fin 2) k →+* Γ(X, ⊤) :=
  MvPolynomial.eval₂Hom φ (fun i => if i = 0 then 1 else a)

@[simp] theorem chartCoordinateMap_X_zero {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    chartCoordinateMap X φ a (MvPolynomial.X 0) = 1 := by
  simp [chartCoordinateMap]

@[simp] theorem chartCoordinateMap_X_one {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    chartCoordinateMap X φ a (MvPolynomial.X 1) = a := by
  simp [chartCoordinateMap]

private theorem coordinate_mem_degree_one {k : Type u} [Field k]
    (i : Fin 2) : (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈
      standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem chartCoordinateMap_irrelevant_eq_top {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    (HomogeneousIdeal.irrelevant (standardGrading k)).toIdeal.map
      (chartCoordinateMap X φ a) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hmem : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      (HomogeneousIdeal.irrelevant (standardGrading k)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < (1 : ℕ))
      (coordinate_mem_degree_one 0)
  convert Ideal.mem_map_of_mem _ hmem using 1
  exact (chartCoordinateMap_X_zero X φ a).symm

/-- The first affine chart of the projective-line map associated to a
regular function, with no claim yet about transition to `[a⁻¹:1]`. -/
def projectiveChartMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    X ⟶ projectiveLine k := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  exact Proj.fromOfGlobalSections (standardGrading k)
    (chartCoordinateMap X φ a) (chartCoordinateMap_irrelevant_eq_top X φ a)

/-- The zero homogeneous coordinate stays nonzero throughout this chart. -/
theorem projectiveChartMap_preimage_xzero {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    projectiveChartMap X φ a ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) = ⊤ := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  change Proj.fromOfGlobalSections (standardGrading k)
      (chartCoordinateMap X φ a) (chartCoordinateMap_irrelevant_eq_top X φ a) ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) = ⊤
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ (by decide : 0 < (1 : ℕ))
    (coordinate_mem_degree_one 0), chartCoordinateMap_X_zero]
  simp

/-- In this chart, the other homogeneous coordinate vanishes precisely
where the regular function `a` vanishes. -/
theorem projectiveChartMap_preimage_xone {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    projectiveChartMap X φ a ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) =
        X.basicOpen a := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  change Proj.fromOfGlobalSections (standardGrading k)
      (chartCoordinateMap X φ a) (chartCoordinateMap_irrelevant_eq_top X φ a) ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) = X.basicOpen a
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ (by decide : 0 < (1 : ℕ))
    (coordinate_mem_degree_one 1), chartCoordinateMap_X_one]

/-- The reciprocal chart sends `b` to the homogeneous coordinates `[b:1]`. -/
def reverseChartCoordinateMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    MvPolynomial (Fin 2) k →+* Γ(X, ⊤) :=
  MvPolynomial.eval₂Hom φ (fun i => if i = 1 then 1 else b)

@[simp] theorem reverseChartCoordinateMap_X_zero {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    reverseChartCoordinateMap X φ b (MvPolynomial.X 0) = b := by
  simp [reverseChartCoordinateMap]

@[simp] theorem reverseChartCoordinateMap_X_one {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    reverseChartCoordinateMap X φ b (MvPolynomial.X 1) = 1 := by
  simp [reverseChartCoordinateMap]

theorem reverseChartCoordinateMap_irrelevant_eq_top {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    (HomogeneousIdeal.irrelevant (standardGrading k)).toIdeal.map
      (reverseChartCoordinateMap X φ b) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hmem : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ∈
      (HomogeneousIdeal.irrelevant (standardGrading k)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < (1 : ℕ))
      (coordinate_mem_degree_one 1)
  convert Ideal.mem_map_of_mem _ hmem using 1
  exact (reverseChartCoordinateMap_X_one X φ b).symm

def projectiveReverseChartMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    X ⟶ projectiveLine k := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  exact Proj.fromOfGlobalSections (standardGrading k)
    (reverseChartCoordinateMap X φ b)
      (reverseChartCoordinateMap_irrelevant_eq_top X φ b)

theorem projectiveReverseChartMap_preimage_xone {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    projectiveReverseChartMap X φ b ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) = ⊤ := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  change Proj.fromOfGlobalSections (standardGrading k)
      (reverseChartCoordinateMap X φ b)
        (reverseChartCoordinateMap_irrelevant_eq_top X φ b) ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) = ⊤
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ (by decide : 0 < (1 : ℕ))
    (coordinate_mem_degree_one 1), reverseChartCoordinateMap_X_one]
  simp

theorem projectiveReverseChartMap_preimage_xzero {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    projectiveReverseChartMap X φ b ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) =
        X.basicOpen b := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  change Proj.fromOfGlobalSections (standardGrading k)
      (reverseChartCoordinateMap X φ b)
        (reverseChartCoordinateMap_irrelevant_eq_top X φ b) ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) = X.basicOpen b
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ (by decide : 0 < (1 : ℕ))
    (coordinate_mem_degree_one 0), reverseChartCoordinateMap_X_zero]

end Negativity
