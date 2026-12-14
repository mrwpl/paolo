import FanoThreefolds.NativeGenusSevenConstructionScalarPolynomialEvaluation
import FanoThreefolds.NativeGenusSevenConstructionAmbientValues

namespace FanoThreefolds.PanelE.GenusSeven.Spinor

private theorem alternatingPart_eval {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (z : Fin 16 → R) :
    alternatingPart (φ ∘ z) = φ ∘ alternatingPart z := by
  funext i
  fin_cases i <;> rfl

/-- Evaluation of the universal scalar-chart graph at the all-ones tuple.
The ten Cartan equations and the ten alternating coordinates determine the
normalized vector over the coefficient field. -/
theorem scalar_graph_evalAtOnes (k : Type*) [Field k] :
    (evalAtOnes k (Fin 10)) ∘ graphVector (MvPolynomial.X (R := k) (σ := Fin 10)) =
      graphVector (fun _ : Fin 10 => (1 : k)) := by
  let v : Fin 10 → MvPolynomial (Fin 10) k := MvPolynomial.X
  let ev := evalAtOnes k (Fin 10)
  let z := ev ∘ graphVector v
  have hs : z 0 = 1 := ev.map_one
  have equations (i : Fin 10) : cartanValue z i = 0 :=
    (cartanValue_map ev (graphVector v) i).symm.trans
      ((congrArg ev (graphVector_vanishes v i)).trans ev.map_zero)
  have coords : alternatingPart z = ev ∘ v :=
    (alternatingPart_eval ev (graphVector v)).trans
      (congrArg (fun a : Fin 10 → MvPolynomial (Fin 10) k => ev ∘ a)
        (alternatingPart_vector 1 v (PanelB.Plucker.signedFive v)))
  have ones : alternatingPart z = (fun _ : Fin 10 => (1 : k)) :=
    coords.trans (evalAtOnes_variables k (Fin 10))
  exact ((normalized_iff (z := z) hs).1 equations).trans (congrArg graphVector ones)

theorem scalar_graph_polynomial_ne_zero (k : Type*) [Field k] (i : Fin 16) :
    graphVector (MvPolynomial.X (R := k) (σ := Fin 10)) i ≠ 0 :=
  polynomial_coordinates_ne_zero_of_evalAtOnes _ _ (scalar_graph_evalAtOnes k) (graph_all_nonzero k) i

end FanoThreefolds.PanelE.GenusSeven.Spinor
