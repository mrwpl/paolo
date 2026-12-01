import Negativity.ProjectiveZeroInfinityFibers

/-! Pullback of the two actual projective coordinate generators along
the direct affine charts of a rational-function map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

/-- The direct first affine-chart map lands in `D₊(X₀)` everywhere. -/
theorem firstOverlapAffineMap_preimage_firstChart
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    firstOverlapAffineMap X φ a ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) = ⊤ := by
  unfold firstOverlapAffineMap
  simp only [Scheme.Hom.comp_preimage]
  simp

/-- The reciprocal direct affine-chart map lands in `D₊(X₁)` everywhere. -/
theorem secondAffineChartMap_preimage_secondChart
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    secondAffineChartMap X φ b ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) = ⊤ := by
  unfold secondAffineChartMap
  simp only [Scheme.Hom.comp_preimage]
  simp

end Negativity
