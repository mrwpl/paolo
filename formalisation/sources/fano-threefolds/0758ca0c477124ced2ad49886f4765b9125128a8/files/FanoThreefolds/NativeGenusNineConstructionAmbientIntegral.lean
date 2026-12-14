import FanoThreefolds.NativeGenusNineConstructionAffineSmooth
import FanoThreefolds.NativeGenusNineConstructionSamplePoints
import FanoThreefolds.PanelBRestartConstructionBoundaryCharts
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

theorem ambient_integral (k : Type u) [Field k] [CharZero k] :
    IsIntegral (lagrangianIdeal k).subscheme := by
  obtain ⟨x, hx⟩ := common_point k
  exact FanoThreefolds.PanelB.Plucker.integral_of_common_charts (openChart k)
    (iSup_transversal_eq_top k) (chart_integral k) x hx

theorem ambient_dimension_six (k : Type u) [Field k] [CharZero k] :
    topologicalKrullDim (lagrangianIdeal k).subscheme = 6 := by
  letI := ambient_smooth_dimension k
  letI : Nonempty (lagrangianIdeal k).subscheme := ⟨(common_point k).choose⟩
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 6
    ((lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13)

end FanoThreefolds.PanelE.GenusNine.Transversal
