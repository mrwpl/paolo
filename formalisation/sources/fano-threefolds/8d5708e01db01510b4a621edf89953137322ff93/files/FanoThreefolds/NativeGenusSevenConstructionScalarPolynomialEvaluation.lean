import Mathlib.Algebra.MvPolynomial.Eval

namespace FanoThreefolds.PanelE.GenusSeven.Spinor

variable {k ι τ : Type*} [CommSemiring k]

/-- Evaluation with every polynomial variable equal to one. -/
noncomputable def evalAtOnes (k ι : Type*) [CommSemiring k] : MvPolynomial ι k →+* k :=
  MvPolynomial.eval (fun _ => (1 : k))

theorem evalAtOnes_variables (k ι : Type*) [CommSemiring k] :
    (evalAtOnes k ι) ∘ (MvPolynomial.X : ι → MvPolynomial ι k) = (fun _ => (1 : k)) :=
  funext fun j => MvPolynomial.eval_X (f := fun _ : ι => (1 : k)) j

/-- An actual nonzero value detects a nonzero polynomial in each coordinate. -/
theorem polynomial_coordinates_ne_zero_of_evalAtOnes
    (z : τ → MvPolynomial ι k) (v : τ → k) (values : (evalAtOnes k ι) ∘ z = v)
    (nonzero : ∀ j, v j ≠ 0) (j : τ) : z j ≠ 0 := by
  intro hz
  exact nonzero j ((congrFun values j).symm.trans
    ((congrArg (evalAtOnes k ι) hz).trans (evalAtOnes k ι).map_zero))

end FanoThreefolds.PanelE.GenusSeven.Spinor
