import FanoThreefolds.NativeGenusSevenConstructionAmbientCommonPoint
import FanoThreefolds.PanelBRestartConstructionBoundaryCharts

open AlgebraicGeometry Stacks.ProjectiveChart

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem integral_affine_open {Y : Scheme.{u}} (U : Y.Opens) (hU : IsAffineOpen U)
    [IsDomain Γ(Y,U)] : IsIntegral U.toScheme :=
  IsIntegral.of_isIso hU.isoSpec.inv

theorem open_integral (k : Type u) [Field k] (j : Fin 16) :
    IsIntegral (subschemeChart (embedding k) j).toScheme := by
  letI : IsDomain (ChartRing k j) :=
    (chartRingEquiv k j).toMulEquiv.isDomain (MvPolynomial (Fin 10) k)
  exact integral_affine_open _ (isAffineOpen_subschemeChart (embedding k) j)

theorem ambient_integral (k : Type u) [Field k] : IsIntegral (ambient k) := by
  obtain ⟨x,hx⟩ := common_point k
  exact PanelB.Plucker.integral_of_common_charts (subschemeChart (embedding k))
    (iSup_subschemeChart_eq_top (embedding k)) (open_integral k) x hx

end FanoThreefolds.PanelE.GenusSeven.Spinor
