import FanoThreefolds.LowGenusQuadraticPairPrime
import FanoThreefolds.LowGenusQuadricFactorial

open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.QuadricNet

theorem second_notMem_singleton {k : Type u} [Field k] {n : ℕ}
    (v : Fin 3 → polyGrading k n 2) (ind : LinearIndependent k v) :
    (v 1).val ∉ Ideal.span {(v 0).val} := by
  intro incl
  have incl' : (v 1).val ∈ Ideal.span {(v 0).val,(v 0).val} := by simpa using incl
  obtain ⟨a,b,eq⟩ := scalars_of_mem_homogeneous_pair (v 0) (v 0) (v 1) incl'
  apply ind.notMem_span_image (s := ({0} : Set (Fin 3))) (x := 1) (by decide)
  rw [Set.image_singleton, ← eq, ← add_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem first_two_prime {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (v : Fin 3 → polyGrading k n 2) (ind : LinearIndependent k v)
    (p : Ideal (MvPolynomial (Fin (n+1)) k)) [p.IsPrime] (each : ∀ i, (v i).val ∈ p)
    (low : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (high : ¬ ∃ l : Fin 4 → polyGrading k n 1,
      (v 0).val = (l 0).val * (l 1).val + (l 2).val * (l 3).val) :
    (Ideal.span {(v 0).val}).IsPrime ∧ (Ideal.span {(v 0).val,(v 1).val}).IsPrime := by
  obtain ⟨dom,fac⟩ := QuadricFactorial.quotient_ufd_of_not_sum_two_products (v 0) high
  letI := dom
  letI := fac
  exact ⟨(Ideal.Quotient.isDomain_iff_prime _).mp dom,
    pairPrime_of_factorial (v 0) (v 1) p (each 0) (each 1) low (second_notMem_singleton v ind)⟩

/-- Three independent quadric relations form a regular sequence when their first quadric
admits no four-linear-form factorization and the integral image has no linear relation. -/
theorem regularTriple_of_equations {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (v : Fin 3 → polyGrading k n 2) (ind : LinearIndependent k v)
    (p : Ideal (MvPolynomial (Fin (n+1)) k)) [p.IsPrime] (each : ∀ i, (v i).val ∈ p)
    (low : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (high : ¬ ∃ l : Fin 4 → polyGrading k n 1,
      (v 0).val = (l 0).val * (l 1).val + (l 2).val * (l 3).val) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (n+1)) k)
      [(v 0).val,(v 1).val,(v 2).val] := by
  obtain ⟨first,pair⟩ := first_two_prime v ind p each low high
  exact regular_of_prime_pair (by decide : 0 < 2) v ind first pair

end FanoThreefolds.PanelE.QuadricNet
