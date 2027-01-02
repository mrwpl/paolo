import RationalCurves.TruncatedJets
import RationalCurves.PolynomialAnnihilator

/-!
# Directed equations in a trivialised fibre

Version 13, lines 216–231 and 263–266. The two equations descend to
different truncations. The action below is t ↦ a t, not scalar
multiplication of the target coordinates.
-/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {K I J A : Type*} [Field K] [Fintype I] {k e : ℕ}

def pfaff (ω : EulerForm K I e) (P : I → K[X]) : K[X] :=
  ∑ i, MvPolynomial.eval₂Hom C P (ω.coeff i) * derivative (P i)

theorem pfaff_congr {P Q : I → K[X]}
    (h : ∀ i, reduce (k+1) (P i) = reduce (k+1) (Q i)) (ω : EulerForm K I e) :
    reduce k (pfaff ω P) = reduce k (pfaff ω Q) := by
  rw [pfaff, pfaff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, velocity_congr (h i),
    eval_congr (fun j => weaken (h j) (Nat.le_succ k))]

def Directed (k : ℕ) (G : A → MvPolynomial I K) (ω : J → EulerForm K I e)
    (P : I → K[X]) : Prop :=
  (∀ a, reduce (k+1) (MvPolynomial.eval₂Hom C P (G a)) = 0) ∧
  (∀ j, reduce k (pfaff (ω j) P) = 0)

theorem directed_congr {P Q : I → K[X]}
    (h : ∀ i, reduce (k+1) (P i) = reduce (k+1) (Q i))
    (G : A → MvPolynomial I K) (ω : J → EulerForm K I e) :
    Directed k G ω P ↔ Directed k G ω Q := by
  simp only [Directed, eval_congr h, pfaff_congr h]

def reparam {R : Type*} [CommRing R] (a : R) : R[X] →+* R[X] := compRingHom (C a * X)

theorem reparam_coeff {R : Type*} [CommRing R] (a : R) (p : R[X]) (q : ℕ) :
    (reparam a p).coeff q = a ^ q * p.coeff q := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, coeff_add, coeff_add, hp, hr, mul_add]
  | monomial n c =>
    rw [reparam, coe_compRingHom_apply, monomial_comp, mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = q
    · simp [h, mul_comm]
    · simp [h, Ne.symm h]

def scale {s : I → K} (a : K) (P : Based s k) : Based s k where
  poly i := reparam a (P.poly i)
  centre i := by rw [reparam_coeff, pow_zero, one_mul, P.centre]
  bound i := natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [reparam_coeff, coeff_eq_zero_of_natDegree_lt ((P.bound i).trans_lt hn), mul_zero]

omit [Fintype I] in
theorem block_weight {s : I → K} (a : K) (P : Based s k) (q : Fin k) :
    blockEquiv s k (scale a P) q = a^(q.val+1) • blockEquiv s k P q := by
  funext i
  exact reparam_coeff a (P.poly i) (q.val+1)

theorem reparam_derivative (a : K) (p : K[X]) :
    derivative (reparam a p) = C a * reparam a (derivative p) := by
  ext i
  rw [coeff_derivative, reparam_coeff, coeff_C_mul, reparam_coeff, coeff_derivative, pow_succ]
  ring

omit [Fintype I] in
theorem reparam_eval (a : K) (P : I → K[X]) (G : MvPolynomial I K) :
    reparam a (MvPolynomial.eval₂Hom C P G) =
      MvPolynomial.eval₂Hom C (fun i => reparam a (P i)) G := by
  have h : (reparam a).comp C = C := by
    ext x
    simp [reparam]
  rw [MvPolynomial.map_eval₂Hom, h]

theorem reparam_pfaff (a : K) (P : I → K[X]) (ω : EulerForm K I e) :
    pfaff ω (fun i => reparam a (P i)) = C a * reparam a (pfaff ω P) := by
  rw [pfaff, pfaff, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reparam_derivative, map_mul, reparam_eval]
  ring

theorem reparam_zero (a : K) {p : K[X]} (h : reduce k p = 0) :
    reduce k (reparam a p) = 0 := by
  rw [reduce_zero_iff, X_pow_dvd_iff] at *
  intro i hi
  rw [reparam_coeff, h i hi, mul_zero]

theorem Directed.reparametrize {G : A → MvPolynomial I K} {ω : J → EulerForm K I e}
    {P : I → K[X]} (h : Directed k G ω P) (a : K) :
    Directed k G ω (fun i => reparam a (P i)) := by
  constructor
  · intro i
    rw [← reparam_eval]
    exact reparam_zero a (h.1 i)
  · intro j
    rw [reparam_pfaff, map_mul, reparam_zero a (h.2 j), mul_zero]

end
end RationalCurves.Jets
