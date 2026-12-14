import FanoThreefolds.NativeGenusTenConstructionModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FanoThreefolds.PanelE.GenusTen.Adjoint

variable {R : Type*} [CommRing R]

/-- Swap 2 with 3 and 5 with 6, negating basis vectors 1 and 4.
Negate the resulting bivector so that the first entry is exactly x₁.
The overall sign cancels from every degree-two equation. -/
def reflection (x : Fin 14 → R) : Fin 14 → R :=
  ![x 1, x 0, x 4, -x 5, x 2, -x 3, x 6, x 8, x 7,
    x 9, x 11, x 10, -x 12, x 12 + x 13]

theorem reflection_square (x : Fin 14 → R) : reflection (reflection x) = x := by
  funext a
  fin_cases a <;> simp [reflection] <;> ring

/-- The induced signed permutation in the frozen order of four-tuples. -/
def reflectionEquations (b : Fin 35 → R) : Fin 35 → R :=
  ![b 0, b 4, -b 6, -b 5, b 1, -b 3, -b 2, b 8, b 7, b 9,
    b 10, -b 12, -b 11, -b 17, -b 16, -b 18, -b 14, -b 13, -b 15, b 19,
    -b 20, b 22, b 21, b 27, b 26, b 28, b 24, b 23, b 25, -b 29,
    b 31, b 30, b 32, b 34, b 33]

set_option maxHeartbeats 1800000 in
theorem reflection_pfaffians (x : Fin 14 → R) :
    pluckerPfaffians (fun a b : R => a * b) (adjointPlucker (reflection x)) =
      reflectionEquations (pluckerPfaffians (fun a b : R => a * b) (adjointPlucker x)) := by
  funext q
  fin_cases q <;> simp [reflectionEquations, pluckerPfaffians, adjointPlucker, reflection] <;> ring

private theorem reflection_zero : reflectionEquations (0 : Fin 35 → R) = 0 := by
  funext q
  fin_cases q <;> simp [reflectionEquations]

theorem reflection_preserves (x : Fin 14 → R) :
    pluckerPfaffians (fun a b : R => a * b) (adjointPlucker (reflection x)) = 0 ↔
      pluckerPfaffians (fun a b : R => a * b) (adjointPlucker x) = 0 := by
  have step (y : Fin 14 → R)
      (hy : pluckerPfaffians (fun a b : R => a * b) (adjointPlucker y) = 0) :
      pluckerPfaffians (fun a b : R => a * b) (adjointPlucker (reflection y)) = 0 := by
    rw [reflection_pfaffians, hy, reflection_zero]
  refine ⟨fun h => ?_, step x⟩
  simpa only [reflection_square] using step _ h

theorem reflection_map {S : Type*} [CommRing S] (κ : R →+* S) (x : Fin 14 → R) :
    κ ∘ reflection x = reflection (κ ∘ x) := by
  funext i
  fin_cases i <;> simp [reflection]

end FanoThreefolds.PanelE.GenusTen.Adjoint
