import FanoThreefolds.NativeGenusTenConstructionModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FanoThreefolds.PanelE.GenusTen.Adjoint

variable {R : Type*} [CommRing R]

/-- Read the alternating matrix in the basis permuted by (123)(456).
Its last entry is the old p₃₆, determined by the trace equation. -/
def rotation (x : Fin 14 → R) : Fin 14 → R :=
  ![x 3, x 2, x 5, x 4, x 0, x 1, -x 7, -x 8, x 6,
    -x 10, -x 11, x 9, x 13, -(x 12 + x 13)]

theorem rotation_cube (x : Fin 14 → R) : rotation (rotation (rotation x)) = x := by
  funext a
  fin_cases a <;> simp [rotation] <;> ring

/-- Signs from sorting each rotated four-tuple in the frozen Pfaffian order. -/
def rotationEquations (b : Fin 35 → R) : Fin 35 → R :=
  ![b 0, b 11, b 12, b 10, -b 2, -b 3, -b 1, b 15, -b 13, -b 14,
    -b 5, -b 6, -b 4, b 18, -b 16, -b 17, b 9, -b 7, -b 8, b 19,
    b 21, b 22, b 20, b 32, -b 30, -b 31, -b 25, b 23, b 24, b 33,
    -b 28, b 26, b 27, b 34, b 29]

set_option maxHeartbeats 1800000 in
theorem rotation_pfaffians (x : Fin 14 → R) :
    pluckerPfaffians (fun a b : R => a * b) (adjointPlucker (rotation x)) =
      rotationEquations (pluckerPfaffians (fun a b : R => a * b) (adjointPlucker x)) := by
  funext q
  fin_cases q <;> simp [rotationEquations, pluckerPfaffians, adjointPlucker, rotation] <;> ring

private theorem rotation_zero : rotationEquations (0 : Fin 35 → R) = 0 := by
  funext q
  fin_cases q <;> simp [rotationEquations]

theorem rotation_preserves (x : Fin 14 → R) :
    pluckerPfaffians (fun a b : R => a * b) (adjointPlucker (rotation x)) = 0 ↔
      pluckerPfaffians (fun a b : R => a * b) (adjointPlucker x) = 0 := by
  have step (y : Fin 14 → R)
      (hy : pluckerPfaffians (fun a b : R => a * b) (adjointPlucker y) = 0) :
      pluckerPfaffians (fun a b : R => a * b) (adjointPlucker (rotation y)) = 0 := by
    rw [rotation_pfaffians, hy, rotation_zero]
  refine ⟨fun h => ?_, step x⟩
  simpa only [rotation_cube] using step _ (step _ h)

theorem rotation_map {S : Type*} [CommRing S] (κ : R →+* S) (x : Fin 14 → R) :
    κ ∘ rotation x = rotation (κ ∘ x) := by
  funext i
  fin_cases i <;> simp [rotation]

end FanoThreefolds.PanelE.GenusTen.Adjoint
