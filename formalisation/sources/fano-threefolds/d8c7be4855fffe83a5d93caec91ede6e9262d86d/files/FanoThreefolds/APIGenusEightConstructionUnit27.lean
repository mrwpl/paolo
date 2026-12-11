import FanoThreefolds.APIGenusEightConstructionUnit24
import FanoThreefolds.APIGenusEightConstructionUnit25

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {m : ℕ}

noncomputable def cellEvaluation {σ : Type u} (t : Fin 15) (f : MvPolynomial (Fin 14) k →ₐ[k] MvPolynomial σ k) : polyGrading k 14 1 →ₗ[k] MvPolynomial σ k :=
  (f.toLinearMap.comp (dehomLin t)).copy (fun l : polyGrading k 14 1 => f (dehomCoeff k t l.val)) (funext fun l => congrArg f (dehomLin_eq t l).symm)

theorem regular_choice [CharZero k] (σ : Fin 15 → Type u) [∀ t, Fintype (σ t)] (f : ∀ t, MvPolynomial (Fin 14) k →ₐ[k] MvPolynomial (σ t) k) (L : Fin (m+1) → polyGrading k 14 1) :
    let v := fun t (l : polyGrading k 14 1) => f t (dehomCoeff k t l.val)
    let good := fun {a : ℕ} (l : Fin a → polyGrading k 14 1) => ∀ t (x : σ t → k), (∀ i, eval x (v t (l i)) = 0) → ∃ e : Fin a ↪ σ t, (Matrix.of fun i j => eval x (pderiv (e i) (v t (l j)))).det ≠ 0
    good L → ∃ s : Fin m → k, good (Jets.shorter L s) :=
  Jets.simultaneous_shortening σ (fun t => cellEvaluation t (f t)) L

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame