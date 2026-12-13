import FanoThreefolds.NativeGenusTenConstructionRotation
import FanoThreefolds.NativeGenusTenConstructionReflection

namespace FanoThreefolds.PanelE.GenusTen.Adjoint

variable {R : Type*} [CommRing R]

def rotationEquiv : (Fin 14 → R) ≃ (Fin 14 → R) where
  toFun := rotation
  invFun := fun x => rotation (rotation x)
  left_inv := rotation_cube
  right_inv := rotation_cube

def reflectionEquiv : (Fin 14 → R) ≃ (Fin 14 → R) where
  toFun := reflection
  invFun := reflection
  left_inv := reflection_square
  right_inv := reflection_square

/-- In pivot order 15, 16, 24, 26, 34, 35, each frame carries the chosen
mixed coordinate to p₁₅ with coefficient one. -/
def frame : Fin 6 → ((Fin 14 → R) ≃ (Fin 14 → R)) :=
  let r := rotationEquiv (R := R)
  let s := reflectionEquiv (R := R)
  ![Equiv.refl _, s, r.trans s, r, r.trans r, (r.trans r).trans s]

theorem frame_pivot (i : Fin 6) (x : Fin 14 → R) :
    frame i x 0 = x (Fin.castAdd 8 i) := by
  fin_cases i <;> rfl

theorem frame_symm_pivot (i : Fin 6) (x : Fin 14 → R) :
    (frame i).symm x (Fin.castAdd 8 i) = x 0 := by
  rw [← frame_pivot i ((frame i).symm x), Equiv.apply_symm_apply]

theorem frame_preserves (i : Fin 6) (x : Fin 14 → R) :
    pluckerPfaffians (fun a b : R => a * b) (adjointPlucker (frame i x)) = 0 ↔
      pluckerPfaffians (fun a b : R => a * b) (adjointPlucker x) = 0 := by
  fin_cases i
  · rfl
  · exact reflection_preserves x
  · exact (reflection_preserves (rotation x)).trans (rotation_preserves x)
  · exact rotation_preserves x
  · exact (rotation_preserves (rotation x)).trans (rotation_preserves x)
  · exact (reflection_preserves (rotation (rotation x))).trans
      ((rotation_preserves (rotation x)).trans (rotation_preserves x))

theorem frame_solution (i : Fin 6) (x : Fin 14 → R) :
    (∀ q, pluckerPfaffians (fun a b : R => a * b) (adjointPlucker (frame i x)) q = 0) ↔
      ∀ q, pluckerPfaffians (fun a b : R => a * b) (adjointPlucker x) q = 0 := by
  constructor
  · intro h q
    exact congrFun ((frame_preserves i x).mp (funext h)) q
  · intro h q
    exact congrFun ((frame_preserves i x).mpr (funext h)) q

/-- Transport in both directions commutes with changing the coefficient ring. -/
theorem frame_map {S : Type*} [CommRing S] (κ : R →+* S) (i : Fin 6) (x : Fin 14 → R) :
    κ ∘ (frame i x) = frame i (κ ∘ x) := by
  have twice := (rotation_map κ (rotation x)).trans (congrArg rotation (rotation_map κ x))
  fin_cases i
  · rfl
  · exact reflection_map κ x
  · exact (reflection_map κ (rotation x)).trans (congrArg reflection (rotation_map κ x))
  · exact rotation_map κ x
  · exact twice
  · exact (reflection_map κ (rotation (rotation x))).trans (congrArg reflection twice)

theorem frame_symm_map {S : Type*} [CommRing S] (κ : R →+* S) (i : Fin 6) (x : Fin 14 → R) :
    κ ∘ ((frame i).symm x) = (frame i).symm (κ ∘ x) := by
  apply (frame i).injective
  rw [Equiv.apply_symm_apply, ← frame_map, Equiv.apply_symm_apply]

end FanoThreefolds.PanelE.GenusTen.Adjoint
