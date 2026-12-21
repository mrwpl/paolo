import FanoThreefolds.NativeGenusTenConstructionModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FanoThreefolds.PanelE.GenusTen.Adjoint

variable {R : Type*} [CommRing R]

/-- The 35 frozen Plücker equations evaluated in the test ring. -/
def values (x : Fin 14 → R) : Fin 35 → R :=
  pluckerPfaffians (fun a b : R => a * b) (adjointPlucker x)

theorem contraction (x : Fin 14 → R) : splitContraction (adjointPlucker x) = 0 := by
  funext a
  fin_cases a <;> simp [splitContraction, adjointPlucker] <;> ring

theorem coordinates (x : Fin 14 → R) : adjointCoordinates (adjointPlucker x) = x := by
  funext a
  fin_cases a <;> rfl

/-- Rows of the two-plane in the chart with pivot columns 1 and 5.
The parameter order is e, f, i, j, h. -/
def firstRow (t : Fin 5 → R) : Fin 7 → R :=
  ![-t 1, 1, -t 4 - t 0 * t 3 + t 1 * t 2, t 0, t 1 ^ 2 - t 2 * t 0, 0, t 2]

def secondRow (t : Fin 5 → R) : Fin 7 → R :=
  ![-t 2, 0, t 2 ^ 2 - t 1 * t 3, t 1, t 4, 1, t 3]

def minors (u v : Fin 7 → R) (a b : Fin 7) : R := u a * v b - v a * u b

/-- The fourteen homogeneous coordinates on p₁₅ = 1. The auxiliary entries
A, B, C are p₂₅, p₁₂, p₄₅, respectively. -/
def graph (t : Fin 5 → R) : Fin 14 → R :=
  let e := t 0
  let f := t 1
  let i := t 2
  let j := t 3
  let h := t 4
  let A := -h - e * j + f * i
  let B := i ^ 2 - f * j
  let C := f ^ 2 - i * e
  ![1, j, h * A - B * C, A * j - B * i, e * h - f * C, e,
    f * A - B * e, f, B, -i, C * j - h * i, C, h, A]

def parameters (x : Fin 14 → R) : Fin 5 → R := ![x 5, x 7, -x 9, x 1, x 12]

theorem graph_pivot (t : Fin 5 → R) : graph t 0 = 1 := rfl

theorem parameters_graph (t : Fin 5 → R) : parameters (graph t) = t := by
  funext a
  fin_cases a <;> simp [parameters, graph]

theorem graph_contraction (t : Fin 5 → R) : splitContraction (adjointPlucker (graph t)) = 0 :=
  contraction _

set_option maxHeartbeats 1500000 in
theorem graph_minors (t : Fin 5 → R) :
    adjointPlucker (graph t) = minors (firstRow t) (secondRow t) := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [adjointPlucker, graph, minors, firstRow, secondRow] <;> ring

private theorem minor_relation (u v : Fin 7 → R) (a b c d : Fin 7) :
    minors u v a b * minors u v c d - minors u v a c * minors u v b d +
      minors u v a d * minors u v b c = 0 := by
  unfold minors
  ring

/-- A single determinant identity proves all equations in the frozen order. -/
theorem minors_vanish (u v : Fin 7 → R) (q : Fin 35) :
    pluckerPfaffians (fun a b : R => a * b) (minors u v) q = 0 := by
  simp only [pluckerPfaffians, minor_relation]
  fin_cases q <;> rfl

theorem graph_vanishes (t : Fin 5 → R) (q : Fin 35) : values (graph t) q = 0 := by
  unfold values
  rw [graph_minors]
  exact minors_vanish _ _ _

end FanoThreefolds.PanelE.GenusTen.Adjoint
