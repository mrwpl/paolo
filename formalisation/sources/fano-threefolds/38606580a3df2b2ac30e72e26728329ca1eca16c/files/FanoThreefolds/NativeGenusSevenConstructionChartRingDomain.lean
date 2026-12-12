import FanoThreefolds.NativeGenusSevenConstructionAffineCharts

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor

/-- The alternating-matrix presentation makes every spinor pivot chart
an affine scheme whose coordinate ring is a domain. -/
theorem chartRing_isDomain (k : Type u) [Field k] (j : Fin 16) : IsDomain (ChartRing k j) :=
  MulEquiv.isDomain (MvPolynomial (Fin 10) k) (chartRingEquiv k j).toMulEquiv

end FanoThreefolds.PanelE.GenusSeven.Spinor
