import FanoThreefolds.PanelBPentagonAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

open MvPolynomial
namespace FanoThreefolds.PanelB.Pentagon
noncomputable section

variable (k : Type*) [Field k] [CharZero k]

/-- Solve the two linear equations on the affine chart of the six-hyperplane
section on which the seventh linear form is one. -/
def solvedVariables : Fin 5 → MvPolynomial (Fin 3) k :=
  ![X 0, X 1, X 2, -4*X 0-3*X 1-2*X 2-1, 3*X 0+2*X 1+X 2+1]

def solvedEquation (i : Fin 5) : MvPolynomial (Fin 3) k :=
  solvedVariables k i * solvedVariables k (i+2)

abbrev solvedIdeal := Ideal.span (Set.range (solvedEquation k))
abbrev SolvedAlgebra := MvPolynomial (Fin 3) k ⧸ solvedIdeal k

private def fwdPoly : MvPolynomial (Fin 5) k →ₐ[k] SolvedAlgebra k :=
  (Ideal.Quotient.mkₐ k (solvedIdeal k)).comp (aeval (solvedVariables k))

private theorem fwd_kills (j : Fin 7) : fwdPoly k (sliceEquation k j) = 0 := by
  have h (i : Fin 5) :
      Ideal.Quotient.mk (solvedIdeal k) (solvedVariables k i * solvedVariables k (i+2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  have two (a b : Fin 5) : fwdPoly k (X a * X b) =
      Ideal.Quotient.mk (solvedIdeal k) (solvedVariables k a * solvedVariables k b) := by
    change Ideal.Quotient.mk (solvedIdeal k) (aeval (solvedVariables k) (X a * X b)) = _
    simp only [map_mul,aeval_X]
  have zero_of_substitution (q : MvPolynomial (Fin 5) k)
      (hq : aeval (solvedVariables k) q = 0) : fwdPoly k q = 0 := by
    change Ideal.Quotient.mk (solvedIdeal k) (aeval (solvedVariables k) q) = 0
    rw [hq,map_zero]
  fin_cases j
  · exact (two 0 2).trans (h 0)
  · exact (two 1 3).trans (h 1)
  · exact (two 2 4).trans (h 2)
  · exact (two 3 0).trans (h 3)
  · exact (two 4 1).trans (h 4)
  · apply zero_of_substitution
    simp [sliceEquation,solvedVariables,map_ofNat] <;> ring
  · apply zero_of_substitution
    simp [sliceEquation,solvedVariables,map_ofNat] <;> ring

def eliminate : SliceAlgebra k →ₐ[k] SolvedAlgebra k :=
  Ideal.Quotient.liftₐ (sliceIdeal k) (fwdPoly k) (by
    have h : sliceIdeal k ≤ RingHom.ker (fwdPoly k).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact fwd_kills k j
    exact fun _ hf => h hf)

private def backPoly : MvPolynomial (Fin 3) k →ₐ[k] SliceAlgebra k :=
  aeval (fun i => residue k (i.castLE (by decide : 3 ≤ 5)))

private theorem back_solved (i : Fin 5) :
    backPoly k (solvedVariables k i) = residue k i := by
  have s := residue_total k
  have w := residue_weight k
  fin_cases i <;> simp [backPoly,solvedVariables]
  · linear_combination w - 4*s
  · linear_combination 3*s - w

def retain : SolvedAlgebra k →ₐ[k] SliceAlgebra k :=
  Ideal.Quotient.liftₐ (solvedIdeal k) (backPoly k) (by
    have h : solvedIdeal k ≤ RingHom.ker (backPoly k).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change backPoly k _ = 0
      rw [solvedEquation,map_mul,back_solved,back_solved,residue_nonadjacent]
    exact fun _ hf => h hf)

theorem retain_eliminate (i : Fin 5) :
    retain k (eliminate k (residue k i)) = residue k i := by
  change backPoly k (aeval (solvedVariables k) (X i)) = _
  rw [aeval_X,back_solved]

/-- The dehomogenized section in its three actual affine coordinates has
the full coordinate algebra of five reduced points over the coefficient field. -/
def solvedSplit : SolvedAlgebra k ≃ₐ[k] (Fin 5 → k) := by
  let e : SolvedAlgebra k ≃ₐ[k] SliceAlgebra k :=
    AlgEquiv.ofAlgHom (retain k) (eliminate k) (by
      apply Ideal.Quotient.algHom_ext
      ext i
      exact retain_eliminate k i) (by
      apply Ideal.Quotient.algHom_ext
      ext i
      change eliminate k (backPoly k (X i)) = Ideal.Quotient.mk (solvedIdeal k) (X i)
      rw [backPoly,aeval_X]
      change Ideal.Quotient.mk (solvedIdeal k)
        (aeval (solvedVariables k) (X (R := k) (i.castLE (by decide : 3 ≤ 5)))) = _
      rw [aeval_X]
      fin_cases i <;> rfl)
  exact e.trans (splitSlice k)

end
end FanoThreefolds.PanelB.Pentagon
