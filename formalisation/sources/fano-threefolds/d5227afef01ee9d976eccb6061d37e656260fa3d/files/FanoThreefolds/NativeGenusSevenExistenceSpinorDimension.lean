import FanoThreefolds.NativeGenusSevenConstructionAffineCharts
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveChart

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- The zero-coordinate affine chart of the Cartan scheme over the given field
has ten independent polynomial coordinates. -/
theorem spinor_dimension_lower (k : Type u) [Field k] :
    (10 : WithBot ℕ∞) ≤ topologicalKrullDim (spinorIdeal k).subscheme := by
  let X := (spinorIdeal k).subscheme
  let U := subschemeChart (spinorIdeal k).subschemeι (0 : Fin 16)
  have affine : IsAffineOpen U := isAffineOpen_subschemeChart _ _
  have chart : Γ(X, U) ≃+* MvPolynomial (Fin 10) k := Spinor.chartRingEquiv k (0 : Fin 16)
  have polynomialDimension : ringKrullDim (MvPolynomial (Fin 10) k) = (10 : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ENat.card_eq_coe_natCard]
    simp
  calc
    (10 : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin 10) k) := polynomialDimension.symm
    _ = ringKrullDim Γ(X, U) := (ringKrullDim_eq_of_ringEquiv chart).symm
    _ = topologicalKrullDim (Spec Γ(X, U)) :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm
    _ = topologicalKrullDim U :=
      (IsHomeomorph.topologicalKrullDim_eq _ affine.isoSpec.hom.homeomorph.isHomeomorph).symm
    _ ≤ topologicalKrullDim X := topologicalKrullDim_subspace_le X (U : Set X)

end
end FanoThreefolds.PanelE.GenusSeven.Existence
