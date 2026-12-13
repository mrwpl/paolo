import FanoThreefolds.NativeGenusSevenConstructionAffineCharts
import FanoThreefolds.NativeGenusSevenConstructionScalarGraphEvaluation

namespace FanoThreefolds.PanelE.GenusSeven.Spinor

private theorem scalar_chart_value {R : Type*} [CommRing R] (v : Fin 10 → R) (t : Fin 16) :
    chartVector (0 : Fin 16) v t = graphVector v t := rfl

/-- Each coordinate of the spinor embedding is a nonzero function on the scalar
chart, by its image under the actual chart-ring isomorphism. -/
theorem scalar_chart_coordinate_ne_zero (k : Type*) [Field k] (t : Fin 16) :
    schemeCoordinates k 0 t ≠ 0 := by
  let v : Fin 10 → MvPolynomial (Fin 10) k := MvPolynomial.X
  have value : chartRingEquiv k 0 (schemeCoordinates k 0 t) = graphVector v t :=
    (chartRingEquiv_coordinate k 0 t).trans (scalar_chart_value v t)
  intro hz
  exact scalar_graph_polynomial_ne_zero k t
    (value.symm.trans ((congrArg (chartRingEquiv k 0) hz).trans (chartRingEquiv k 0).map_zero))

end FanoThreefolds.PanelE.GenusSeven.Spinor
