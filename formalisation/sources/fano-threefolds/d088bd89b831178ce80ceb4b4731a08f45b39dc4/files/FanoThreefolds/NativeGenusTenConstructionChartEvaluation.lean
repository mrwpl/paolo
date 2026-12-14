import FanoThreefolds.NativeGenusTenConstructionGraph

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.GenusTen.Adjoint

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k R : Type*} [CommRing k] [CommRing R]

set_option maxHeartbeats 1000000 in
private theorem send_pfaffians {V W : Type*} [AddCommGroup W]
    (prod : V → V → W) (e : W →+ R)
    (p : Fin 7 → Fin 7 → V) (r : Fin 7 → Fin 7 → R)
    (h : ∀ a b c d, e (prod (p a b) (p c d)) = r a b * r c d) (q : Fin 35) :
    e (pluckerPfaffians prod p q) = pluckerPfaffians (fun a b : R => a * b) r q := by
  fin_cases q <;> simp [pluckerPfaffians, h]

set_option maxHeartbeats 1000000 in
private theorem send_entries {V : Type*} [AddCommGroup V] (e : V →+ R)
    (x : Fin 14 → V) (a b : Fin 7) :
    e (adjointPlucker x a b) = adjointPlucker (e ∘ x) a b := by
  fin_cases a <;> fin_cases b <;> simp [adjointPlucker]

/-- Evaluation of the actual homogeneous quadrics, including after restriction
to an affine chart or passing to a residue ring. -/
theorem evalAdjointHom (φ : MvPolynomial (Fin 14) k →+* R) (q : Fin 35) :
    φ (adjointQuadrics k q).val = values (φ ∘ X) q := by
  let z : Fin 14 → polyGrading k 13 1 := fun i => ⟨X i, isHomogeneous_X k i⟩
  let prod (a b : polyGrading k 13 1) : polyGrading k 13 2 :=
    ⟨a.val * b.val, a.property.mul b.property⟩
  let e : (polyGrading k 13 2) →+ R :=
    { toFun := fun a => φ a.val
      map_zero' := map_zero φ
      map_add' := fun a b => map_add φ a.val b.val }
  let e₁ : (polyGrading k 13 1) →+ R :=
    { toFun := fun a => φ a.val
      map_zero' := map_zero φ
      map_add' := fun a b => map_add φ a.val b.val }
  have entry (a b : Fin 7) :
      φ (adjointPlucker z a b).val = adjointPlucker (φ ∘ X) a b :=
    send_entries e₁ z a b
  refine send_pfaffians prod e (adjointPlucker z) (adjointPlucker (φ ∘ X)) ?_ q
  intro a b c d
  exact (map_mul φ (adjointPlucker z a b).val (adjointPlucker z c d).val).trans
    (congrArg₂ (fun r s : R => r * s) (entry a b) (entry c d))

theorem eval_adjointQuadrics (κ : k →+* R) (x : Fin 14 → R) (q : Fin 35) :
    eval₂Hom κ x (adjointQuadrics k q).val = values x q := by
  have vars : (eval₂Hom κ x) ∘ X = x := funext (fun i => eval₂Hom_X' κ x i)
  rw [evalAdjointHom, vars]

end FanoThreefolds.PanelE.GenusTen.Adjoint
