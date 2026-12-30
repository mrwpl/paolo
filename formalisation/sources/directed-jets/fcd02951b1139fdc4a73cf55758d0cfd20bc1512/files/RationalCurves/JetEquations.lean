import RationalCurves.DirectedJets
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Equations of the directed-jet fibre

Version 13, lines 314–339. Use the indeterminates B_(q,i) of weight q
and keep the centre fixed. The coefficient of t^n in the cone condition
has weight n. The same coefficient in the Pfaffian condition has weight
n+1 because the velocity is differentiated.
-/

open Polynomial MvPolynomial
namespace RationalCurves.Jets
noncomputable section

variable {I K : Type*} [Field K] {k e : ℕ}

abbrev Coords (k : ℕ) (I K : Type*) [Field K] := MvPolynomial (Fin k × I) K

def wt (x : Fin k × I) := x.1.val + 1

def universal (k : ℕ) (s : I → K) : I → Polynomial (Coords k I K) :=
  ((blockEquiv (fun i => MvPolynomial.C (s i)) k).symm
    (fun q i => MvPolynomial.X (q,i))).poly

theorem universal_zero (s : I → K) (i : I) :
    (universal k s i).coeff 0 = MvPolynomial.C (s i) :=
  Based.centre _ _

theorem universal_block (s : I → K) (q : Fin k) (i : I) :
    (universal k s i).coeff (q.val+1) = MvPolynomial.X (q,i) :=
  congrFun (congrFun ((blockEquiv (fun i => MvPolynomial.C (s i)) k).apply_symm_apply
    (fun j l => MvPolynomial.X (j,l))) q) i

theorem universal_weight (s : I → K) (i : I) (n : ℕ) :
    IsWeightedHomogeneous wt ((universal k s i).coeff n) n := by
  cases n with
  | zero =>
    rw [universal_zero]
    exact isWeightedHomogeneous_C _ _
  | succ n =>
    by_cases h : n < k
    · rw [universal_block s ⟨n,h⟩ i]
      exact isWeightedHomogeneous_X _ _ _
    · have hb : (universal k s i).natDegree ≤ k := Based.bound _ _
      rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega))]
      exact isWeightedHomogeneous_zero _ _ _

theorem weighted_product (p q : Polynomial (Coords k I K)) (d : ℕ)
    (hp : ∀ n, IsWeightedHomogeneous wt (p.coeff n) n)
    (hq : ∀ n, IsWeightedHomogeneous wt (q.coeff n) (n+d)) (n : ℕ) :
    IsWeightedHomogeneous wt ((p*q).coeff n) (n+d) := by
  rw [Polynomial.coeff_mul]
  refine IsWeightedHomogeneous.sum _ _ _ fun ij hij => ?_
  have he := (hp ij.1).mul (hq ij.2)
  rw [← add_assoc, Finset.mem_antidiagonal.mp hij] at he
  exact he

def equation (k : ℕ) (s : I → K) (G : MvPolynomial I K) : Polynomial (Coords k I K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (universal k s) G

theorem equation_weight (s : I → K) (G : MvPolynomial I K) (n : ℕ) :
    IsWeightedHomogeneous wt ((equation k s G).coeff n) n := by
  unfold equation
  induction G using MvPolynomial.induction_on generalizing n with
  | C a =>
    rw [eval₂Hom_C, RingHom.comp_apply]
    cases n with
    | zero =>
      rw [Polynomial.coeff_C_zero]
      exact isWeightedHomogeneous_C _ _
    | succ n =>
      rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
      exact isWeightedHomogeneous_zero _ _ _
  | add p q hp hq => rw [map_add, Polynomial.coeff_add]; exact (hp n).add (hq n)
  | mul_X p i hp =>
    rw [map_mul, eval₂Hom_X']
    exact weighted_product _ _ 0 hp (universal_weight s i) n

theorem velocity_weight (s : I → K) (i : I) (n : ℕ) :
    IsWeightedHomogeneous wt ((derivative (universal k s i)).coeff n) (n+1) := by
  rw [coeff_derivative, mul_comm]
  simpa using (universal_weight (k := k) s i (n+1)).C_mul ((n : K)+1)

variable [Fintype I]

def pfaffEquation (k : ℕ) (s : I → K) (ω : EulerForm K I e) : Polynomial (Coords k I K) :=
  ∑ i, equation k s (ω.coeff i) * derivative (universal k s i)

theorem pfaff_weight (s : I → K) (ω : EulerForm K I e) (n : ℕ) :
    IsWeightedHomogeneous wt ((pfaffEquation k s ω).coeff n) (n+1) := by
  rw [pfaffEquation, finsetSum_coeff]
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    weighted_product _ _ 1 (equation_weight s (ω.coeff i)) (velocity_weight s i) n

end
end RationalCurves.Jets
