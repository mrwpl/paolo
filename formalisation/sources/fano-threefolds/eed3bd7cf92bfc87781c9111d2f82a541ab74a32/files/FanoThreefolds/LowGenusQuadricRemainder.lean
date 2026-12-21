import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

open MvPolynomial

namespace FanoThreefolds.PanelE.QuadricFactorial

variable {k ι : Type*} [Field k]

private theorem degreeOne_parts (a : MvPolynomial ι k) (h : a.totalDegree = 1) :
    a = homogeneousComponent 0 a + homogeneousComponent 1 a := by
  simpa only [h, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
    (sum_homogeneousComponent a).symm

theorem prime_quadratic_of_no_linear_product (Q : homogeneousSubmodule ι k 2)
    (nosplit : ¬ ∃ a b : homogeneousSubmodule ι k 1, Q.val = a.val * b.val) : Prime Q.val := by
  have nonzero : Q.val ≠ 0 := fun h => nosplit ⟨0, 0, by simpa using h⟩
  have degree := MvPolynomial.IsHomogeneous.totalDegree Q.property nonzero
  apply Irreducible.prime
  refine ⟨fun u => ?_, ?_⟩
  · have h := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u).2
    omega
  intro a b eq
  have nz : a * b ≠ 0 := eq ▸ nonzero
  have na := left_ne_zero_of_mul nz
  have nb := right_ne_zero_of_mul nz
  have sum : a.totalDegree + b.totalDegree = 2 := by
    rw [← totalDegree_mul_of_isDomain na nb, ← eq, degree]
  have unit {c : MvPolynomial ι k} (ne : c ≠ 0) (d : c.totalDegree = 0) : IsUnit c := by
    have constant := totalDegree_eq_zero_iff_eq_C.mp d
    have h : c.coeff 0 ≠ 0 := fun z => ne (constant.trans (by simp [z]))
    have u : IsUnit (C (c.coeff 0) : MvPolynomial ι k) := (isUnit_iff_ne_zero.mpr h).map C
    exact (congrArg IsUnit constant).mpr u
  by_cases ca : a.totalDegree = 0
  · exact Or.inl (unit na ca)
  by_cases cb : b.totalDegree = 0
  · exact Or.inr (unit nb cb)
  let a₀ := homogeneousComponent 0 a
  let a₁ := homogeneousComponent 1 a
  let b₀ := homogeneousComponent 0 b
  let b₁ := homogeneousComponent 1 b
  have a0 : a₀.IsHomogeneous 0 := homogeneousComponent_mem ..
  have a1 : a₁.IsHomogeneous 1 := homogeneousComponent_mem ..
  have b0 : b₀.IsHomogeneous 0 := homogeneousComponent_mem ..
  have b1 : b₁.IsHomogeneous 1 := homogeneousComponent_mem ..
  have factors : Q.val = (a₀ + a₁) * (b₀ + b₁) :=
    eq.trans (congrArg₂ (· * ·) (degreeOne_parts a (by omega)) (degreeOne_parts b (by omega)))
  have top := congrArg (homogeneousComponent 2) factors
  apply False.elim
  apply nosplit
  refine ⟨⟨a₁, a1⟩, ⟨b₁, b1⟩, ?_⟩
  simpa [add_mul, mul_add, homogeneousComponent_of_mem Q.property,
    homogeneousComponent_of_mem (a0.mul b0), homogeneousComponent_of_mem (a0.mul b1),
    homogeneousComponent_of_mem (a1.mul b0), homogeneousComponent_of_mem (a1.mul b1)] using top

end FanoThreefolds.PanelE.QuadricFactorial
