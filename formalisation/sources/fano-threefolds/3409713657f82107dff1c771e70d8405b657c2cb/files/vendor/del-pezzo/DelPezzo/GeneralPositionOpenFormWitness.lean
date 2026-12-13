import DelPezzo.GeneralPositionOpenExplicit
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import StacksFrontier.RingTheory.MvPolynomial.HomogeneousBasis
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial
open Stacks.ProjectiveChart (dehomCoeff)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

universe u

namespace DelPezzo.PlaneConfiguration.Explicit

noncomputable section

variable (k : Type u) [Field k]

private def exponents (d : ℕ) (p : ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (d - p.1 - p.2) + Finsupp.single 1 p.1 + Finsupp.single 2 p.2

/-- Enumerating all affine monomials of total degree at most d gives the
coordinates of every homogeneous degree-d plane equation in the zero chart. -/
private theorem homogeneous_coordinates {n d : ℕ} (p : Fin n → ℕ × ℕ)
    (hi : Function.Injective p) (hd : ∀ i, (p i).1 + (p i).2 ≤ d)
    (hc : Nat.card {m : Fin 3 →₀ ℕ | m.degree = d} = n)
    (F : polyGrading k 2 d) :
    ∃ c : Fin n → k,
      dehomCoeff k (0 : Fin 3) F.val =
        ∑ i, C (c i) * X 0 ^ (p i).1 * X 1 ^ (p i).2 ∧
      (c = 0 → F.val = 0) := by
  classical
  let v (i : Fin n) : {m : Fin 3 →₀ ℕ | m.degree = d} := ⟨exponents d (p i), by
    change (exponents d (p i)).degree = d
    simp only [exponents, map_add, Finsupp.degree_single]
    have := hd i
    omega⟩
  have hinj : Function.Injective v := by
    intro i j h
    apply hi
    apply Prod.ext
    · simpa [v, exponents, Finsupp.single_apply] using
        congrArg (fun m : {m : Fin 3 →₀ ℕ | m.degree = d} => m.val 1) h
    · simpa [v, exponents, Finsupp.single_apply] using
        congrArg (fun m : {m : Fin 3 →₀ ℕ | m.degree = d} => m.val 2) h
  letI : Finite {m : Fin 3 →₀ ℕ | m.degree = d} := Finsupp.finite_of_degree_eq d
  let e : Fin n ≃ {m : Fin 3 →₀ ℕ | m.degree = d} :=
    Equiv.ofBijective v ((Nat.bijective_iff_injective_and_card _).2
      ⟨hinj, by rw [Nat.card_fin, hc]⟩)
  let b := (basisHomogeneousSubmodule (Fin 3) k d).reindex e.symm
  let c (i : Fin n) := b.repr F i
  have hb (i : Fin n) : (b i : MvPolynomial (Fin 3) k) =
      X 0 ^ (d - (p i).1 - (p i).2) * X 1 ^ (p i).1 * X 2 ^ (p i).2 := by
    rw [show b i = basisHomogeneousSubmodule (Fin 3) k d (v i) from
      Module.Basis.reindex_apply _ _ _, coe_basisHomogeneousSubmodule_apply]
    change monomial (Finsupp.single 0 _ + Finsupp.single 1 _ + Finsupp.single 2 _) 1 = _
    rw [monomial_add_single, monomial_add_single, ← X_pow_eq_monomial]
  have hh : F.val = ∑ i, C (c i) *
      (X 0 ^ (d - (p i).1 - (p i).2) * X 1 ^ (p i).1 * X 2 ^ (p i).2) := by
    have h := congrArg Subtype.val (b.sum_repr F)
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower,
      MvPolynomial.smul_eq_C_mul, hb, c] using h.symm
  refine ⟨c, ?_, fun hz => ?_⟩
  · rw [hh, Stacks.ProjectiveChart.dehomCoeff_eq_aeval]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
      show finSuccEquiv' (0 : Fin 3) 0 = none from rfl,
      show finSuccEquiv' (0 : Fin 3) 1 = some 0 from rfl,
      show finSuccEquiv' (0 : Fin 3) 2 = some 1 from rfl,
      Option.elim_none, Option.elim_some, one_pow, one_mul, mul_assoc]
  · simp [hh, hz]

variable [CharZero k]

/-- Affine coordinates of the explicit ordered point. -/
def affineWitness (i : Fin 8) : Fin 2 → k := ![parameter k i, (parameter k i)^3]

private def lineMonomials : Fin 3 → ℕ × ℕ := ![(0,0),(1,0),(0,1)]
private def conicMonomials : Fin 6 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1),(0,2)]
private def cubicMonomials : Fin 10 → ℕ × ℕ :=
  ![(0,0),(1,0),(2,0),(3,0),(0,1),(1,1),(2,1),(0,2),(1,2),(0,3)]


/-- Every homogeneous line satisfying the forbidden incidence on the chosen points is zero. -/
theorem lineForm_eq_zero (e : Fin 3 ↪ Fin 8) (F : polyGrading k 2 1)
    (hv : ∀ i, eval (affineWitness k (e i)) (dehomCoeff k (0 : Fin 3) F.val) = 0) : F.val = 0 := by
  obtain ⟨c, hrep, hzero⟩ := homogeneous_coordinates k (d := 1) lineMonomials
    (by unfold Function.Injective; decide) (by decide)
    (by rw [MvPolynomial.nat_card_degree_eq]; decide) F
  apply hzero
  apply line_values k e
  · intro i
    have h := hv i
    rw [hrep] at h
    simp [lineMonomials, Fin.sum_univ_succ, affineWitness] at h
    linear_combination h

/-- Every homogeneous conic satisfying the forbidden incidence on the chosen points is zero. -/
theorem conicForm_eq_zero (e : Fin 6 ↪ Fin 8) (F : polyGrading k 2 2)
    (hv : ∀ i, eval (affineWitness k (e i)) (dehomCoeff k (0 : Fin 3) F.val) = 0) : F.val = 0 := by
  obtain ⟨c, hrep, hzero⟩ := homogeneous_coordinates k (d := 2) conicMonomials
    (by unfold Function.Injective; decide) (by decide)
    (by rw [MvPolynomial.nat_card_degree_eq]; decide) F
  apply hzero
  apply conic_values k e
  · intro i
    have h := hv i
    rw [hrep] at h
    simp [conicMonomials, Fin.sum_univ_succ, affineWitness] at h
    linear_combination h

/-- Every homogeneous cubic satisfying the forbidden incidence on the chosen points is zero. -/
theorem cubicForm_eq_zero (j : Fin 8) (F : polyGrading k 2 3)
    (hv : ∀ i, eval (affineWitness k i) (dehomCoeff k (0 : Fin 3) F.val) = 0)
    (hj : ∀ l : Fin 2, eval (affineWitness k j) (pderiv l (dehomCoeff k (0 : Fin 3) F.val)) = 0) : F.val = 0 := by
  obtain ⟨c, hrep, hzero⟩ := homogeneous_coordinates k (d := 3) cubicMonomials
    (by unfold Function.Injective; decide) (by decide)
    (by rw [MvPolynomial.nat_card_degree_eq]; decide) F
  apply hzero
  apply cubic_values_and_jet k j
  · intro i
    have h := hv i
    rw [hrep] at h
    simp [cubicMonomials, Fin.sum_univ_succ, affineWitness] at h
    linear_combination h
  · have h := hj 0
    rw [hrep] at h
    simp [cubicMonomials, Fin.sum_univ_succ, affineWitness, pderiv_mul,
      pderiv_pow, pderiv_X, Pi.single_apply] at h
    linear_combination h
  · have h := hj 1
    rw [hrep] at h
    simp [cubicMonomials, Fin.sum_univ_succ, affineWitness, pderiv_mul,
      pderiv_pow, pderiv_X, Pi.single_apply] at h
    linear_combination h

end
end DelPezzo.PlaneConfiguration.Explicit
