import FanoThreefolds.NativeGenusSevenConstructionOrthogonalChartFamilies
import Mathlib.Data.Fin.Tuple.Basic

namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal

variable {R : Type*} [CommRing R]

theorem scalar_graph_e (a : Fin 10 → R) (r j : Fin 5) :
    graph (evenMask 0) a r (e j) = if r = j then 1 else 0 := by
  have pivot : chosen (evenMask 0) j = e j := by fin_cases j <;> rfl
  exact (congrArg (graph (evenMask 0) a r) pivot.symm).trans (graph_chosen _ _ _ _)

theorem scalar_graph_f (a : Fin 10 → R) (r j : Fin 5) :
    graph (evenMask 0) a r (f j) = PanelB.Plucker.entries a r j := by
  have pivot : other (evenMask 0) j = f j := by fin_cases j <;> rfl
  exact (congrArg (graph (evenMask 0) a r) pivot.symm).trans (graph_other _ _ _ _)

/-- The first five entries of a scalar-chart graph row form the indicated
standard basis vector. Its second five entries are a row of the alternating matrix. -/
theorem scalar_graph_row (a : Fin 10 → R) (r : Fin 5) :
    graph (evenMask 0) a r =
      Fin.append (fun j : Fin 5 => if r = j then 1 else 0) (PanelB.Plucker.entries a r) := by
  let v := graph (evenMask 0) a r
  have coordinates : Fin.append (fun j : Fin 5 => v (e j)) (fun j : Fin 5 => v (f j)) = v :=
    Fin.append_castAdd_natAdd (m := 5) (n := 5) (f := v)
  exact coordinates.symm.trans
    (congrArg₂ (fun x y : Fin 5 → R => Fin.append x y)
      (funext (scalar_graph_e a r)) (funext (scalar_graph_f a r)))

private def rowOfEntry : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
private def colOfEntry : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]

/-- Recover the ten entries of an alternating two-form from its matrix,
after a scalar comparison of the matrices. -/
theorem alternating_entries_eq_of_mul {a b : Fin 10 → R} (s : R)
    (eqn : ∀ r j, PanelB.Plucker.entries b r j = PanelB.Plucker.entries a r j * s) :
    b = fun i => s * a i := by
  have upper (v : Fin 10 → R) (i : Fin 10) :
      PanelB.Plucker.entries v (rowOfEntry i) (colOfEntry i) = v i := by
    fin_cases i <;> rfl
  exact funext fun i => (upper b i).symm.trans ((eqn (rowOfEntry i) (colOfEntry i)).trans
    ((congrArg (· * s) (upper a i)).trans (mul_comm _ _)))

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
