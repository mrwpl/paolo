import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic.Ring

/-!
# The Euler relation and the fibrewise polynomial annihilator

Version 13, lines 147–172 and 197–202. We establish the linear-algebra
step *from* exactness of the evaluated sequence. The global choice of the
twist, generation of the kernel sheaf and the fibre exactness assertion
for the actual sheaf are separate geometric obligations.
-/

open MvPolynomial Submodule

namespace RationalCurves
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] {e : ℕ}

/-- The coefficient polynomials of a twisted Pfaffian form in the Euler
kernel. The manuscript uses e = δ − 1. -/
structure EulerForm (K I : Type*) [Field K] [Fintype I] (e : ℕ) where
  coeff : I → MvPolynomial I K
  homogeneous : ∀ i, (coeff i).IsHomogeneous e
  euler : ∑ i, X i * coeff i = 0

namespace EulerForm

/-- Evaluation in the first variable, retaining linearity in velocity. -/
def atPoint (ω : EulerForm K I e) (z : I → K) : Module.Dual K (I → K) :=
  ∑ i, (eval z (ω.coeff i)) • (LinearMap.proj i : (I → K) →ₗ[K] K)

theorem atPoint_apply (ω : EulerForm K I e) (z v : I → K) :
    ω.atPoint z v = ∑ i, eval z (ω.coeff i) * v i := by
  simp [atPoint, LinearMap.sum_apply]

theorem radial (ω : EulerForm K I e) (z : I → K) : ω.atPoint z z = 0 := by
  have h := congrArg (eval z) ω.euler
  rw [atPoint_apply]
  simpa only [map_sum, map_zero, map_mul, eval_X, mul_comm] using h

theorem scale_eval {p : MvPolynomial I K} (hp : p.IsHomogeneous e) (z : I → K) (a : K) :
    eval (a • z) p = a^e * eval z p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h]
  ring

theorem rescale (ω : EulerForm K I e) (z v : I → K) (a b : K) :
    ω.atPoint (a • z) (b • v) = a^e * b * ω.atPoint z v := by
  rw [atPoint_apply, atPoint_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scale_eval (ω.homogeneous i), Pi.smul_apply, smul_eq_mul]
  ring

/-- Choosing the nonzero representative z identifies the Euler quotient
with the tangent space at [z]. The quotient exists for all z. -/
abbrev EulerQuotient (z : I → K) := (I → K) ⧸ (K ∙ z)

def downstairs (ω : EulerForm K I e) (z : I → K) :
    Module.Dual K (EulerQuotient z) :=
  (K ∙ z).liftQ (ω.atPoint z) ((span_singleton_le_iff_mem _ _).mpr
    (LinearMap.mem_ker.mpr (ω.radial z)))

theorem downstairs_mk (ω : EulerForm K I e) (z v : I → K) :
    ω.downstairs z ((K ∙ z).mkQ v) = ω.atPoint z v := rfl

/-- The left map in the evaluated sequence, using the actual polynomial
covectors. For a finite index J the source is the direct sum of copies of K. -/
def formMap (ω : J → EulerForm K I e) (z : I → K) :
    (J →₀ K) →ₗ[K] Module.Dual K (EulerQuotient z) :=
  Finsupp.linearCombination K (fun j => (ω j).downstairs z)

theorem span_annihilator (ω : J → EulerForm K I e) (z : I → K)
    (V : Submodule K (EulerQuotient z))
    (h : Function.Exact (formMap ω z) V.dualRestrict) :
    span K (Set.range fun j => (ω j).downstairs z) = V.dualAnnihilator := by
  change _ = LinearMap.ker V.dualRestrict
  rw [h.linearMap_ker_eq, formMap, Finsupp.range_linearCombination]

/-- The common kernel upstairs is precisely the inverse image of V.
This works in all characteristics and on arbitrary tangent subspaces. -/
theorem kernel_iff (ω : J → EulerForm K I e) (z : I → K)
    (V : Submodule K (EulerQuotient z))
    (h : Function.Exact (formMap ω z) V.dualRestrict) (v : I → K) :
    (∀ j, (ω j).atPoint z v = 0) ↔ (K ∙ z).mkQ v ∈ V := by
  have hspan := span_annihilator ω z V h
  have heq := congrArg (fun S : Submodule K (Module.Dual K (EulerQuotient z)) =>
    (S.dualCoannihilator : Set (EulerQuotient z))) hspan
  change ((span K (Set.range fun j => (ω j).downstairs z)).dualCoannihilator :
    Set (EulerQuotient z)) = (V.dualAnnihilator.dualCoannihilator : Set _) at heq
  rw [coe_dualCoannihilator_span, Subspace.dualAnnihilator_dualCoannihilator_eq] at heq
  simpa only [Set.mem_ofPred_eq, Set.forall_mem_range, SetLike.mem_coe, downstairs_mk] using
    Set.ext_iff.mp heq ((K ∙ z).mkQ v)

end EulerForm
end
end RationalCurves
