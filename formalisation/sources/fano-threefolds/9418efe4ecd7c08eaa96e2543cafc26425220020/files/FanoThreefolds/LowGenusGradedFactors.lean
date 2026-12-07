import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Tactic

open scoped DirectSum Polynomial
namespace FanoThreefolds.PanelE.QuadricNet

variable {R : Type*} [CommRing R] (G : ℕ → AddSubgroup R) [GradedRing G]

/-- Put the degree of a homogeneous element into a separate polynomial variable.
Evaluation at one recovers the original element. -/
private noncomputable def degreePolynomial : R →+* R[X] :=
  (DirectSum.toSemiring
    (fun d => (Polynomial.monomial d : R →ₗ[R] R[X]).toAddMonoidHom.comp (G d).subtype)
    (by exact Polynomial.monomial_zero_one)
    (by intro i j a b; exact (Polynomial.monomial_mul_monomial i j (a : R) (b : R)).symm)).comp
      (DirectSum.decomposeRingEquiv G).toRingHom

private theorem degreePolynomial_homogeneous {d : ℕ} {a : R} (h : a ∈ G d) :
    degreePolynomial G a = Polynomial.monomial d a := by
  have e : (DirectSum.decomposeRingEquiv G).toRingHom a =
      DirectSum.of (fun i => ↥(G i)) d ⟨a,h⟩ := DirectSum.decompose_of_mem G h
  let terms (n : ℕ) : G n →+ R[X] :=
    (Polynomial.monomial n : R →ₗ[R] R[X]).toAddMonoidHom.comp (G n).subtype
  rw [degreePolynomial, RingHom.comp_apply, e]
  change DirectSum.toAddMonoid terms (DirectSum.of (fun i => ↥(G i)) d ⟨a,h⟩) = terms d ⟨a,h⟩
  exact DirectSum.toAddMonoid_of terms d ⟨a,h⟩

private theorem degreePolynomial_one (a : R) : (degreePolynomial G a).eval 1 = a := by
  refine DirectSum.Decomposition.inductionOn G (motive := fun a => (degreePolynomial G a).eval 1 = a)
    (by simp) ?_ ?_ a
  · intro i x
    rw [degreePolynomial_homogeneous G x.property, Polynomial.eval_monomial]
    simp
  · intro x y hx hy
    simp only [map_add, Polynomial.eval_add, hx, hy]

private theorem degreePolynomial_coeff (n : ℕ) (a : R) : (degreePolynomial G a).coeff n ∈ G n := by
  refine DirectSum.Decomposition.inductionOn G (motive := fun a => (degreePolynomial G a).coeff n ∈ G n)
    (by simp) ?_ ?_ a
  · intro i x
    rw [degreePolynomial_homogeneous G x.property, Polynomial.coeff_monomial]
    split_ifs with e
    · subst n
      exact x.property
    · exact zero_mem _
  · intro x y hx hy
    simpa only [map_add, Polynomial.coeff_add] using (G n).add_mem hx hy

private theorem degreePolynomial_constant {a : R} (h : (degreePolynomial G a).natDegree = 0) :
    a ∈ G 0 := by
  have eq := congrArg (Polynomial.eval (1 : R)) (Polynomial.eq_C_of_natDegree_eq_zero h)
  rw [degreePolynomial_one,Polynomial.eval_C] at eq
  exact (congrArg (fun z => z ∈ G 0) eq).mpr (degreePolynomial_coeff G 0 a)

private theorem degreePolynomial_linear {a : R} (h : (degreePolynomial G a).natDegree ≤ 1) :
    ∃ b ∈ G 0, ∃ c ∈ G 1, b+c = a := by
  refine ⟨_,degreePolynomial_coeff G 0 a,_,degreePolynomial_coeff G 1 a,?_⟩
  have eq := congrArg (Polynomial.eval (1 : R)) (Polynomial.eq_X_add_C_of_natDegree_le_one h)
  simpa only [degreePolynomial_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_one, add_comm] using eq.symm

/-- In a graded domain with a field in degree zero, a nonzero quadratic in a prime
containing no nonzero element of degree at most one is irreducible.
The factors are arbitrary elements of the ring. -/
theorem irreducible_quadratic_in_graded_prime [IsDomain R] (p : Ideal R) (hp : p.IsPrime)
    (units : ∀ a ∈ G 0, a ≠ 0 → IsUnit a)
    (low : ∀ a ∈ G 0, ∀ b ∈ G 1, a+b ∈ p → a+b = 0)
    {q : R} (degree : q ∈ G 2) (nz : q ≠ 0) (mem : q ∈ p) : Irreducible q := by
  classical
  refine ⟨fun u => hp.ne_top (p.eq_top_of_isUnit_mem mem u),?_⟩
  intro a b eq
  have na : a ≠ 0 := fun e => nz (by simp [eq,e])
  have nb : b ≠ 0 := fun e => nz (by simp [eq,e])
  have honest {x : R} (n : x ≠ 0) : degreePolynomial G x ≠ 0 := by
    intro e
    apply n
    rw [← degreePolynomial_one G x, e, Polynomial.eval_zero]
  have sum : (degreePolynomial G a).natDegree + (degreePolynomial G b).natDegree = 2 := by
    rw [← Polynomial.natDegree_mul (honest na) (honest nb), ← map_mul, ← eq,
      degreePolynomial_homogeneous G degree]
    simp [Polynomial.natDegree_monomial,nz]
  by_cases ac : (degreePolynomial G a).natDegree = 0
  · exact Or.inl (units a (degreePolynomial_constant G ac) na)
  by_cases bc : (degreePolynomial G b).natDegree = 0
  · exact Or.inr (units b (degreePolynomial_constant G bc) nb)
  have impossible {x : R} (hx : x ≠ 0) (lin : (degreePolynomial G x).natDegree ≤ 1) (inside : x ∈ p) :
      False := by
    obtain ⟨c,hc,d,hd,e⟩ := degreePolynomial_linear G lin
    exact hx (e.symm.trans (low c hc d hd (e.symm ▸ inside)))
  rcases hp.mem_or_mem (eq ▸ mem : a*b ∈ p) with ha | hb
  · exact (impossible na (by omega) ha).elim
  · exact (impossible nb (by omega) hb).elim

end FanoThreefolds.PanelE.QuadricNet
