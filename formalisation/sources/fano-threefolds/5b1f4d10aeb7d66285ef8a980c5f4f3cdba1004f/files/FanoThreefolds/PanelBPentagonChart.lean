import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial
open scoped Polynomial
namespace FanoThreefolds.PanelB.Pentagon

/-- On the five cycle coordinates, a normalized Plücker pivot leaves two adjacent
variables. The hyperplane sum of all coordinates cuts their product at zero. This
description works on points with values in any commutative ring. -/
theorem chart_equations {R : Type*} [CommRing R] (x : Fin 5 → R) (i : Fin 5)
    (pivot : x i = 1) :
    ((∀ j : Fin 5, x j * x (j+2) = 0) ∧ ∑ j, x j = 0) ↔
      (x (i+2) = 0 ∧ x (i+3) = 0 ∧ x (i+4) = -1-x (i+1) ∧
       x (i+1) * (x (i+1)+1) = 0) := by
  constructor
  · rintro ⟨disjoint,total⟩
    have b2 : x (i+2) = 0 := by simpa [pivot] using disjoint i
    have eq5 : i+3+2 = i := by fin_cases i <;> decide
    have b3 : x (i+3) = 0 := by simpa [eq5,pivot] using disjoint (i+3)
    have rot (i : Fin 5) : x i + x (i+1) + x (i+2) + x (i+3) + x (i+4) = ∑ j, x j := by
      fin_cases i <;> simp [Fin.sum_univ_succ] <;> ring
    have sum := (rot i).trans total
    rw [pivot,b2,b3] at sum
    have b4 : x (i+4) = -1-x (i+1) := by linear_combination sum
    have eq6 : i+4+2 = i+1 := by fin_cases i <;> decide
    have prod := disjoint (i+4)
    rw [eq6,b4] at prod
    exact ⟨b2,b3,b4,by linear_combination -prod⟩
  · rintro ⟨b2,b3,b4,prod⟩
    constructor
    · intro j
      fin_cases i <;> fin_cases j <;>
        norm_num [Fin.reduceFinMk,Fin.reduceAdd] at pivot b2 b3 b4 prod ⊢ <;>
        simp_all <;> linear_combination -prod
    · fin_cases i <;> norm_num [Fin.reduceFinMk,Fin.reduceAdd] at pivot b2 b3 b4 ⊢ <;>
        simp [Fin.sum_univ_succ,pivot,b2,b3,b4] <;> ring

/-- The residual affine polynomial has two distinct ordinary roots over the
original coefficient ring; its splitting is an isomorphism of algebras. -/
noncomputable def splitChartAlgebra (R : Type*) [CommRing R] :
    (R[X] ⧸ Ideal.span ({X * (X+1)} : Set R[X])) ≃ₐ[R] R × R := by
  let I : Ideal R[X] := Ideal.span {X - C (0 : R)}
  let J : Ideal R[X] := Ideal.span {X - C (-1 : R)}
  have cop : IsCoprime I J := by
    apply (Ideal.isCoprime_span_singleton_iff _ _).2
    exact ⟨-1,1,by simp [add_assoc]⟩
  have eq : Ideal.span ({X * (X+1)} : Set R[X]) = I ⊓ J := by
    calc
      _ = I * J := by
        dsimp only [I,J]
        rw [Ideal.span_singleton_mul_span_singleton]
        simp
      _ = _ := Ideal.mul_eq_inf_of_isCoprime cop
  let crt := Ideal.quotientInfEquivQuotientProd I J cop
  let crtAlg : (R[X] ⧸ I ⊓ J) ≃ₐ[R] ((R[X] ⧸ I) × (R[X] ⧸ J)) :=
    { crt with commutes' := fun _ => Prod.ext rfl rfl }
  exact (Ideal.quotientEquivAlgOfEq R eq).trans (crtAlg.trans
    ((quotientSpanXSubCAlgEquiv (0 : R)).prodCongr (quotientSpanXSubCAlgEquiv (-1 : R))))

end FanoThreefolds.PanelB.Pentagon
