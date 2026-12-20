import FanoThreefolds.NativeGenusSevenExistenceCartanChartIdeal
import FanoThreefolds.NativeGenusSevenConstructionFlagCharts

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem graph_kernel (k : Type u) [Field k] (t : Fin 16) :
    RingHom.ker (Flag.graphAlgebra (k := k) t).toRingHom = ambientChartIdeal k t :=
  (Flag.graphAlgebra_kernel t).trans (Spinor.formsChartKernel (fun _ : Fin 10 => 2) (cartanQuadrics k) t)


end
end FanoThreefolds.PanelE.GenusSeven.Existence
