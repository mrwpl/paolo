import FanoThreefolds.NativeGenusSixConstructionOrdinaryPencil
import FanoThreefolds.NativeGenusSixConstructionOrdinaryThirdRow

open AlgebraicGeometry CategoryTheory MvPolynomial
open FanoThreefolds.PanelB FanoThreefolds.PanelB.Plucker
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

private def extendPencil (c : Fin 3 × Fin 10 → k) (b : Fin 10 → k) (z : Fin 3 × Fin 10) : k :=
  if z.1 = 2 then b z.2 else c z

private theorem extension_rows (c : Fin 3 × Fin 10 → k) (b : Fin 10 → k) :
    pencilRows (extendPencil c b) = pencilRows c := by
  funext i
  fin_cases i <;> rfl

private theorem extension_combination (c : Fin 3 × Fin 10 → k) (b : Fin 10 → k)
    (t : Fin 3 → k) (j : Fin 10) :
    netCombination (extendPencil c b) t j =
      t 0 * c (0,j) + t 1 * c (1,j) + t 2 * b j := by
  rw [netCombination, Fin.sum_univ_three] <;> rfl

/-- The pencil of the original mixed section can be completed over the same
field to a smooth expected-dimensional net, keeping its two equations fixed. -/
theorem extend_pencil_to_smooth_net [IsAlgClosed k] (c : Fin 3 × Fin 10 → k)
    (Q : polyGrading k 9 2) (ind : LinearIndependent k (pencilRows c))
    [Smooth ((pencilQuadricIdeal c Q).subschemeι ≫ projToSpecCoeff k 9)]
    (dim : topologicalKrullDim (pencilQuadricIdeal c Q).subscheme ≤ 3) :
    ∃ d : Fin 3 × Fin 10 → k, pencilRows d = pencilRows c ∧ IsSmoothExpectedSection k d := by
  obtain ⟨b,avoid⟩ := exists_third_row c
  let d := extendPencil c b
  refine ⟨d, extension_rows c b, smoothExpectedSection_of_dual_avoidance d ?_⟩
  intro t zero
  have bad (i : Fin 5) : five (netCombination d t) i = 0 :=
    (aeval_quadric (netCombination d t) i).symm.trans (zero i)
  by_cases hz : t 2 = 0
  · have eq : netCombination d t = netCombination c t := by
      funext j
      change netCombination (extendPencil c b) t j = _
      rw [extension_combination, netCombination, Fin.sum_univ_three, hz, zero_mul, zero_mul]
    rw [eq] at bad
    exact no_degenerate_pencil c Q ind dim t hz bad
  exfalso
  apply avoid (netCombination d t) (t 2)⁻¹ (-(t 2)⁻¹ * t 0) (-(t 2)⁻¹ * t 1) bad
  funext j
  dsimp only [d]
  rw [extension_combination, mul_add, ← mul_assoc (t 2)⁻¹ (t 2), inv_mul_cancel₀ hz]
  ring

end FanoThreefolds.PanelE.GenusSix.Ordinary
