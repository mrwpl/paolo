import FanoThreefolds.NativeGenusSevenConstructionModel
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- The original spinor chart has precisely the ten dehomogenized Cartan relations. -/
def ambientChartIdeal (k : Type u) [Field k] (t : Fin 16) : Ideal (MvPolynomial (Fin 15) k) :=
  Ideal.span (Set.range fun i : Fin 10 => dehomCoeff k t (cartanQuadrics k i).val)


end
end FanoThreefolds.PanelE.GenusSeven.Existence
