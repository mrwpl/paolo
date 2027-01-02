import RationalCurves.ChartCoefficients
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Linearisation at the constant jet

Version 13, lines 263–269. An infinitesimal variation has free coordinates
εu with ε² = 0. Substitute in the graph equation and use uniqueness to
determine every transverse block, including the higher-order blocks.
-/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {R I J σ : Type*} [CommRing R] {k : ℕ}

theorem eval_linearised {P : σ → R[X]} {ε : R} (he : ∀ i, C ε * P i = 0)
    (p : MvPolynomial σ R) :
    C ε * MvPolynomial.eval₂Hom C P p = C ε * C (MvPolynomial.eval 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, mul_add, mul_add, hp, hq]
  | mul_X p i _ =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', mul_left_comm, he]
    simp

variable [Fintype I] (L : J → I → MvPolynomial (I ⊕ J) R)

def linearResponse (u : I → R[X]) (j : J) : R[X] :=
  ∑ i, C (MvPolynomial.eval 0 (L j i)) * u i

def variation {σ : Type*} (ε : R) (u : σ → R[X]) (i : σ) := C ε * u i

omit [Fintype I] in
theorem variation_zero {ε : R} (he : ε^2 = 0) (u : σ → R[X]) (i : σ) :
    C ε * variation ε u i = 0 := by
  rw [variation, ← mul_assoc, ← map_mul, ← sq, he, map_zero, zero_mul]

theorem variation_solves {ε : R} (he : ε^2 = 0) (u : Based (0 : I → R) k) :
    Solves (polyRhs L (variation ε u.poly)) k
      (variation ε (linearResponse L u.poly)) := by
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
  · simp [variation, linearResponse, finsetSum_coeff, u.centre]
  · apply (natDegree_C_mul_le _ _).trans
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (u.bound i)
  · let P := Sum.elim (variation ε u.poly) (variation ε (linearResponse L u.poly))
    have hP : ∀ x, C ε * P x = 0 := by
      rintro (i|l) <;> exact variation_zero he _ _
    apply congrArg (reduce k)
    change derivative (C ε * ∑ i, C (MvPolynomial.eval 0 (L j i)) * u.poly i) =
      ∑ i, MvPolynomial.eval₂Hom C P (L j i) * derivative (C ε * u.poly i)
    rw [derivative_C_mul, derivative_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivative_C_mul, derivative_C_mul, ← mul_assoc, ← eval_linearised hP, mul_assoc,
      mul_left_comm (C ε)]

/-- Over every square-zero test ring in which 1,...,k are units, the
transverse coefficient of order q is L(0) applied to the q-th free block. -/
theorem linearisation {ε : R} (he : ε^2 = 0) (hu : ∀ n < k, IsUnit (n+1 : R))
    (u : Based (0 : I → R) k) (w : J → R[X])
    (hw : Solves (polyRhs L (variation ε u.poly)) k w) (q : Fin k) (j : J) :
    (w j).coeff (q.val+1) = ∑ i, MvPolynomial.eval 0 (L j i) *
      (variation ε u.poly i).coeff (q.val+1) := by
  rw [unique_solution (poly_compatible L _) hu hw (variation_solves L he u)]
  simp only [variation, linearResponse, coeff_C_mul, finsetSum_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end
end RationalCurves.Jets
