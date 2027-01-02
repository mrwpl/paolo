import MiyaokaMori.Paper.S2WeightedJets.Jets.BasedJetAlgebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Adjoin.Basic

/-! Algebra generators of the actual based-jet algebra. Coefficients of
algebra generators of B generate its based jets: the proof follows the
coefficient addition/scalar/Leibniz identities, not an asserted presentation.
This is a supporting algebraic dictionary; applying it to the actual cone's
coordinate functions is a separate geometric obligation. -/

universe u v
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open AlgebraicGeometry.Scheme.Modules

variable {R B : Type u} {α : Type v} [CommRing R] [CommRing B] [Algebra R B]
  (ε : B →ₐ[R] R) (k : ℕ) (a : α → B)

def coefficientGenerators (q : Fin k × α) : BasedJetAlgebra ε k :=
  BasedJetAlgebra.coeffClass ε k (q.1.val+1) (a q.2)

def coefficientSubalgebra : Subalgebra R (BasedJetAlgebra ε k) :=
  Algebra.adjoin R (Set.range (coefficientGenerators ε k a))

theorem coeffClass_mem_coefficientSubalgebra {b : B}
    (hb : b ∈ Algebra.adjoin R (Set.range a)) :
    ∀ n : ℕ, n ≤ k → BasedJetAlgebra.coeffClass ε k n b ∈ coefficientSubalgebra ε k a := by
  let T := coefficientSubalgebra ε k a
  change ∀ n : ℕ, n ≤ k → BasedJetAlgebra.coeffClass ε k n b ∈ T
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨j, rfl⟩ := hb
    intro n hn
    cases n with
    | zero =>
      change algebraMap R (BasedJetAlgebra ε k) (ε (a j)) ∈ T
      exact T.algebraMap_mem _
    | succ n =>
      exact Algebra.subset_adjoin ⟨(⟨n, by omega⟩, j), rfl⟩
  | algebraMap r =>
    intro n hn
    rw [Algebra.algebraMap_eq_smul_one, BasedJetAlgebra.coeffClass_smul ε k n hn,
      BasedJetAlgebra.coeffClass_one ε k n hn]
    split_ifs
    · rw [mul_one]
      exact T.algebraMap_mem r
    · rw [mul_zero]
      exact T.zero_mem
  | add b c _ _ hb hc =>
    intro n hn
    rw [BasedJetAlgebra.coeffClass_add ε k n hn]
    exact T.add_mem (hb n hn) (hc n hn)
  | mul b c _ _ hb hc =>
    intro n hn
    rw [BasedJetAlgebra.coeffClass_mul ε k n hn]
    apply T.sum_mem
    intro ij hij
    have he : ij.1+ij.2=n := Finset.mem_antidiagonal.mp hij
    exact T.mul_mem (hb ij.1 (by omega)) (hc ij.2 (by omega))

theorem coefficientSubalgebra_eq_top (ha : Algebra.adjoin R (Set.range a) = ⊤) :
    coefficientSubalgebra ε k a = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r => exact (coefficientSubalgebra ε k a).algebraMap_mem r
  | add p q hp hq =>
    simpa only [map_add] using (coefficientSubalgebra ε k a).add_mem hp hq
  | mul_X p q hp =>
    have hq := coeffClass_mem_coefficientSubalgebra ε k a
      (b := q.2) (by rw [ha]; trivial) (q.1.val+1) q.1.isLt
    rw [BasedJetAlgebra.coeffClass_succ ε k q.1.val q.1.isLt] at hq
    simpa only [map_mul] using (coefficientSubalgebra ε k a).mul_mem hp hq

theorem coefficient_eval_surjective (ha : Algebra.adjoin R (Set.range a) = ⊤) :
    Function.Surjective (MvPolynomial.aeval (R := R) (coefficientGenerators ε k a)) := by
  intro x
  have hx : x ∈ (MvPolynomial.aeval (R := R) (coefficientGenerators ε k a)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    change x ∈ coefficientSubalgebra ε k a
    rw [coefficientSubalgebra_eq_top ε k a ha]
    trivial
  exact hx

end
end RationalCurves.JetAlgebra
