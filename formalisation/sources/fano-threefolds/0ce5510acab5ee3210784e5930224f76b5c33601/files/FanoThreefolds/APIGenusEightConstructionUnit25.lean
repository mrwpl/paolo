import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization

open MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

noncomputable def dehomLin (t : Fin 15) : polyGrading k 14 1 →ₗ[k] MvPolynomial (Fin 14) k :=
    ((aeval (fun v => (finSuccEquiv' t v).elim 1 (X (R := k)))) : MvPolynomial (Fin 15) k →ₐ[k] MvPolynomial (Fin 14) k).toLinearMap.comp (polyGrading k 14 1).subtype

theorem dehomLin_eq (t : Fin 15) (l : polyGrading k 14 1) : dehomLin t l = dehomCoeff k t l.val := (dehomCoeff_eq_aeval k t l.val).symm
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
