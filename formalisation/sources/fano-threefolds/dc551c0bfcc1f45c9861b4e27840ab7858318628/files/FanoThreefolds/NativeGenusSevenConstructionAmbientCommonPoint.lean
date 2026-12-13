import FanoThreefolds.NativeGenusSevenConstructionAmbientModel
import FanoThreefolds.NativeGenusSevenConstructionScalarChartPoint
import FanoThreefolds.NativeGenusSevenConstructionAmbientCoordinateOverlap

open AlgebraicGeometry Stacks.ProjectiveChart

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem common_point (k : Type u) [Field k] :
    ∃ x : ambient k, ∀ j, x ∈ subschemeChart (embedding k) j :=
  common_point_of_basicOpen_overlaps (X := (spinorIdeal k).subscheme) (ι := Fin 16)
    (subschemeChart (spinorIdeal k).subschemeι (0 : Fin 16))
    (subschemeChart (spinorIdeal k).subschemeι) (schemeCoordinates k 0)
    (schemeCoordinates_overlap k 0) (scalar_chart_point_in_coordinate_basicOpens k)

end FanoThreefolds.PanelE.GenusSeven.Spinor
