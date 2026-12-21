import FanoThreefolds.NativeGenusTenConstructionGraph
import Mathlib.Tactic.LinearCombination

namespace FanoThreefolds.PanelE.GenusTen.Adjoint

variable {R : Type*} [CommRing R]

/-- At p₁₅ = 1, the Pfaffians 0156, 0135 and 1356 recover the three auxiliary
entries of the two rows. The corresponding frozen equation indices start at zero. -/
private theorem auxiliary_entries {x : Fin 14 → R} (pivot : x 0 = 1)
    (van : ∀ q, values x q = 0) :
    x 8 = (-x 9) ^ 2 - x 7 * x 1 ∧
    x 11 = x 7 ^ 2 - (-x 9) * x 5 ∧
    x 13 = -x 12 - x 5 * x 1 + x 7 * (-x 9) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := van 9
    change (-x 9) * x 9 - (-x 7) * x 1 + x 8 * x 0 = 0 at h
    rw [pivot] at h
    linear_combination h
  · have h := van 5
    change (-x 9) * x 5 - (-x 11) * x 0 + (-x 7) * x 7 = 0 at h
    rw [pivot] at h
    linear_combination h
  · have h := van 28
    change x 7 * x 9 - x 0 * (-(x 12 + x 13)) + x 1 * x 5 = 0 at h
    rw [pivot] at h
    linear_combination h

/-- Five more equations through the same pivot recover the other mixed and
within-triple entries without dividing by any element of the test ring. -/
private theorem other_entries {x : Fin 14 → R} (pivot : x 0 = 1)
    (van : ∀ q, values x q = 0) :
    x 2 = x 12 * x 13 - x 8 * x 11 ∧
    x 3 = x 13 * x 1 - x 8 * (-x 9) ∧
    x 4 = x 5 * x 12 - x 7 * x 11 ∧
    x 6 = x 7 * x 13 - x 8 * x 5 ∧
    x 10 = x 11 * x 1 - x 12 * (-x 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := van 23
    change x 8 * x 11 - x 12 * x 13 + x 0 * x 2 = 0 at h
    rw [pivot] at h
    linear_combination h
  · have h := van 25
    change x 8 * x 9 - x 0 * x 3 + x 1 * x 13 = 0 at h
    rw [pivot] at h
    linear_combination -h
  · have h := van 26
    change x 7 * x 11 - x 12 * x 5 + x 0 * x 4 = 0 at h
    rw [pivot] at h
    linear_combination h
  · have h := van 21
    change x 8 * x 5 - x 7 * x 13 + x 0 * x 6 = 0 at h
    rw [pivot] at h
    linear_combination h
  · have h := van 29
    change x 12 * x 9 - x 0 * x 10 + x 1 * x 11 = 0 at h
    rw [pivot] at h
    linear_combination -h

theorem graph_parameters {x : Fin 14 → R} (pivot : x 0 = 1)
    (van : ∀ q, values x q = 0) : graph (parameters x) = x := by
  obtain ⟨b, c, a⟩ := auxiliary_entries pivot van
  obtain ⟨e2, e3, e4, e6, e10⟩ := other_entries pivot van
  funext t
  fin_cases t <;> simp [graph, parameters, pivot, e2, e3, e4, e6, e10, b, c, a]

/-- The normalized adjoint chart is the graph of five free coordinates over
an arbitrary commutative ring, including rings with nilpotents. -/
theorem normalized_iff {x : Fin 14 → R} (pivot : x 0 = 1) :
    (∀ q, values x q = 0) ↔ x = graph (parameters x) := by
  refine ⟨fun van => (graph_parameters pivot van).symm, ?_⟩
  intro h q
  exact (congrArg (fun z => values z q) h).trans (graph_vanishes _ q)

end FanoThreefolds.PanelE.GenusTen.Adjoint
