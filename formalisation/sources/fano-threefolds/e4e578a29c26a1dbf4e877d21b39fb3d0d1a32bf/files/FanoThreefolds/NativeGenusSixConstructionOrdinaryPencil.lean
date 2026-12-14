import FanoThreefolds.NativeGenusSixConstructionOrdinaryJacobian
import FanoThreefolds.NativeGenusSixConstructionOrdinaryRadicalPoint

open AlgebraicGeometry CategoryTheory MvPolynomial
open FanoThreefolds.PanelB FanoThreefolds.PanelB.Plucker
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

noncomputable abbrev pencilRows (c : Fin 3 × Fin 10 → k) (i : Fin 2) : polyGrading k 9 1 :=
  coefficientLinearForms k c i.castSucc

private theorem pencil_injective (c : Fin 3 × Fin 10 → k) (ind : LinearIndependent k (pencilRows c))
    (t : Fin 3 → k) (last : t 2 = 0) (zero : netCombination c t = 0) : t = 0 := by
  have rel : ∑ i : Fin 2, t i.castSucc • pencilRows c i = 0 := by
    rw [Fin.sum_univ_two]
    apply Subtype.ext
    change (t 0 • ∑ j : Fin 10, C (c (0,j)) * X j) +
      (t 1 • ∑ j : Fin 10, C (c (1,j)) * X j) = 0
    rw [smul_eq_C_mul, smul_eq_C_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : t 0 * c (0,j) + t 1 * c (1,j) = 0 := by
      simpa only [netCombination, Fin.sum_univ_three, last, zero_mul, add_zero, Pi.zero_apply] using
        congrFun zero j
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add, h, map_zero, zero_mul]
  have vanish := Fintype.linearIndependent_iff.mp ind (fun i => t i.castSucc) rel
  funext i
  fin_cases i
  · exact vanish 0
  · exact vanish 1
  · exact last

private theorem pencil_value (c : Fin 3 × Fin 10 → k) (t : Fin 3 → k) (last : t 2 = 0)
    (p : Fin 10 → k) :
    formValue (netCombination c t) p =
      t 0 * formValue (fun b => c (0,b)) p + t 1 * formValue (fun b => c (1,b)) p := by
  unfold formValue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [netCombination, Fin.sum_univ_three, last, zero_mul, add_zero, add_mul, mul_assoc, mul_assoc]

/-- On a smooth three-dimensional section cut out by two independent linear
forms and an actual quadric, every nontrivial pencil member has rank four. -/
theorem no_degenerate_pencil [IsAlgClosed k] (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2)
    (ind : LinearIndependent k (pencilRows c))
    [Smooth ((pencilQuadricIdeal c Q).subschemeι ≫ projToSpecCoeff k 9)]
    (dim : topologicalKrullDim (pencilQuadricIdeal c Q).subscheme ≤ 3)
    (t : Fin 3 → k) (last : t 2 = 0) (bad : ∀ i, five (netCombination c t) i = 0) : t = 0 := by
  classical
  by_contra nt
  have nz : netCombination c t ≠ 0 := fun h => nt (pencil_injective c ind t last h)
  let b : Fin 10 → k := if t 0 = 0 then (fun j => c (0,j)) else (fun j => c (1,j))
  obtain ⟨p,pn,plucker,val,other,quadric,critical⟩ :=
    degenerate_form_quadric_point (netCombination c t) b nz bad Q.val Q.property
  rw [pencil_value c t last p] at val
  apply nt
  refine pencil_regular_at_point c Q dim p pn plucker ?_ ?_ quadric t last critical
  · by_cases ht : t 0 = 0
    · simpa only [b, if_pos ht] using other
    · have second : formValue (fun j => c (1,j)) p = 0 := by
        simpa only [b, if_neg ht] using other
      rw [second, mul_zero, add_zero] at val
      exact (mul_eq_zero.mp val).resolve_left ht
  · by_cases ht : t 0 = 0
    · have h1 : t 1 ≠ 0 := by
        intro h
        apply nt
        funext i
        fin_cases i
        · exact ht
        · exact h
        · exact last
      rw [ht, zero_mul, zero_add] at val
      exact (mul_eq_zero.mp val).resolve_left h1
    · simpa only [b, if_neg ht] using other

end FanoThreefolds.PanelE.GenusSix.Ordinary
