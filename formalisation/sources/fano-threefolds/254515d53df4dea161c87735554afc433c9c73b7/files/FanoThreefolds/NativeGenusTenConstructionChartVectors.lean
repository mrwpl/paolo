import FanoThreefolds.NativeGenusTenConstructionGraphInverse
import FanoThreefolds.NativeGenusTenConstructionPivotFrames

namespace FanoThreefolds.PanelE.GenusTen.Adjoint

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Index in the full coordinate tuple of one of the six mixed pivots. -/
abbrev pivotIndex (i : Fin 6) : Fin 14 := Fin.castAdd 8 i

/-- Five free coordinates on the indicated normalized chart. -/
def chartParameters (i : Fin 6) (x : Fin 14 → R) : Fin 5 → R :=
  parameters (frame i x)

/-- The chart parametrization in the original ordered adjoint coordinates. -/
def chartVector (i : Fin 6) (t : Fin 5 → R) : Fin 14 → R :=
  (frame i).symm (graph t)

theorem chartVector_pivot (i : Fin 6) (t : Fin 5 → R) :
    chartVector i t (pivotIndex i) = 1 :=
  (frame_symm_pivot i (graph t)).trans (graph_pivot t)

theorem chartVector_valid (i : Fin 6) (t : Fin 5 → R) :
    ∀ q, values (chartVector i t) q = 0 := by
  apply (frame_solution i (chartVector i t)).mp
  rw [chartVector, Equiv.apply_symm_apply]
  exact graph_vanishes t

theorem chartParameters_chartVector (i : Fin 6) (t : Fin 5 → R) :
    chartParameters i (chartVector i t) = t := by
  rw [chartParameters, chartVector, Equiv.apply_symm_apply, parameters_graph]

theorem chartVector_recover (i : Fin 6) (x : Fin 14 → R)
    (pivot : x (pivotIndex i) = 1) (van : ∀ q, values x q = 0) :
    chartVector i (chartParameters i x) = x := by
  apply (frame i).injective
  rw [chartVector, Equiv.apply_symm_apply]
  exact graph_parameters ((frame_pivot i x).trans pivot) ((frame_solution i x).mpr van)

theorem chartParameters_map (κ : R →+* S) (i : Fin 6) (x : Fin 14 → R) :
    κ ∘ chartParameters i x = chartParameters i (κ ∘ x) := by
  have m (y : Fin 14 → R) : κ ∘ parameters y = parameters (κ ∘ y) := by
    funext a
    fin_cases a <;> simp [parameters]
  exact (m (frame i x)).trans (congrArg parameters (frame_map κ i x))

theorem chartVector_map (κ : R →+* S) (i : Fin 6) (t : Fin 5 → R) :
    κ ∘ chartVector i t = chartVector i (κ ∘ t) := by
  have m : κ ∘ graph t = graph (κ ∘ t) := by
    funext a
    fin_cases a <;> simp [graph]
  exact (frame_symm_map κ i (graph t)).trans (congrArg (frame i).symm m)

end FanoThreefolds.PanelE.GenusTen.Adjoint
