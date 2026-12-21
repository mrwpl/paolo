import FanoThreefolds.NativeGenusSevenConstructionClifford
import FanoThreefolds.NativeGenusSevenConstructionPureRowCoordinates

namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
variable {R : Type*} [CommRing R]

/-- The degree-one part of Clifford multiplication is contraction with the
two-form minus multiplication by the scalar component. -/
theorem clifford_degree_one_component (w : Fin 10 → R) (z : Fin 16 → R) (j : Fin 5) :
    clifford w z (Fin.castAdd 11 j) =
      (∑ l : Fin 5, w (e l) * PanelB.Plucker.entries (alternatingPart z) l j) - w (f j) * z 0 := by
  fin_cases j <;>
    simp [clifford,alternatingPart,e,f,PanelB.Plucker.entries,Fin.castAdd,Fin.sum_univ_succ] <;> ring

private theorem sum_basis_row (r : Fin 5) (v : Fin 5 → R) :
    (∑ l : Fin 5, (if r = l then 1 else 0) * v l) = v r := by
  simp [ite_mul]

/-- The ten two-form entries of an annihilated vector are determined by
its scalar and the actual ten scalar-chart parameters. -/
theorem scalar_pure_twoForm (a : Fin 10 → R) (z : Fin 16 → R)
    (ann : ∀ r, clifford (graph (evenMask 0) a r) z = 0) :
    alternatingPart z = fun i => z 0 * a i := by
  apply alternating_entries_eq_of_mul (z 0)
  intro r j
  have eqn := (clifford_degree_one_component (graph (evenMask 0) a r) z j).symm.trans
    (congrFun (ann r) (Fin.castAdd 11 j))
  have value := sub_eq_zero.mp eqn
  simp only [scalar_graph_e,scalar_graph_f] at value
  exact (sum_basis_row r (fun l => PanelB.Plucker.entries (alternatingPart z) l j)).symm.trans value

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
