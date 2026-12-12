import FanoThreefolds.NativeGenusSevenConstructionAffineGenericPoint
import FanoThreefolds.NativeGenusSevenConstructionChartRingDomain
import FanoThreefolds.NativeGenusSevenConstructionAmbientChartValues

open AlgebraicGeometry Stacks.ProjectiveChart

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the scalar spinor chart, one point belongs to the principal open of
each of the sixteen normalized spinor coordinates. -/
theorem scalar_chart_point_in_coordinate_basicOpens (k : Type u) [Field k] :
    ∃ x : (spinorIdeal k).subscheme, ∀ j : Fin 16,
      x ∈ (spinorIdeal k).subscheme.basicOpen
        (U := subschemeChart (spinorIdeal k).subschemeι (0 : Fin 16))
        (schemeCoordinates k 0 j) := by
  let U : (spinorIdeal k).subscheme.Opens := subschemeChart (spinorIdeal k).subschemeι (0 : Fin 16)
  have affine : IsAffineOpen U := isAffineOpen_subschemeChart (spinorIdeal k).subschemeι (0 : Fin 16)
  have domain : IsDomain Γ((spinorIdeal k).subscheme, U) := chartRing_isDomain k 0
  obtain ⟨x, hx⟩ := affine_point_of_nonzero_sections (X := (spinorIdeal k).subscheme)
    (U := U) affine domain
  exact ⟨x, fun j => hx (schemeCoordinates k 0 j) (scalar_chart_coordinate_ne_zero k j)⟩

end FanoThreefolds.PanelE.GenusSeven.Spinor
